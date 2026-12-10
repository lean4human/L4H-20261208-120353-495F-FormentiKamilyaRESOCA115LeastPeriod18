import Target
import Window

/-
The finite propagation and cyclic time-column lemmas adapt the corresponding
nine-step arguments from The Omega Institute's FormentiKamilyaRule115.lean,
revision 1f44f6b3dceeb0d9166541bfe1ce609b63ab72ee, Apache-2.0.
-/

/-- The past and current layers, in that order. -/
abbrev Config := (ℤ → Bool) × (ℤ → Bool)

/-- The reversible second-order update with elementary rule 115. -/
def step (s : Config) : Config :=
  (s.2, fun i =>
    Bool.xor (s.1 i) (!(s.2 i) || (s.2 (i - 1) && !(s.2 (i + 1)))))

/-- Both layers have finite support, expressed with a common spatial bound. -/
private def FiniteConfig (s : Config) : Prop :=
  ∃ M : ℤ, ∀ i : ℤ, i < -M ∨ M < i → s.1 i = false ∧ s.2 i = false

def zeroConfig : Config := (fun _ => false, fun _ => false)

private theorem past_at_succ (s : Config) (n : ℕ) :
    (step^[n + 1] s).1 = (step^[n] s).2 := by
  rw [Function.iterate_succ_apply']
  rfl

private theorem current_at_succ (s : Config) (n : ℕ) (i : ℤ) :
    (step^[n + 1] s).2 i =
      Bool.xor ((step^[n] s).1 i)
        (!((step^[n] s).2 i) || ((step^[n] s).2 (i - 1) && !((step^[n] s).2 (i + 1)))) := by
  rw [Function.iterate_succ_apply']
  rfl

theorem zero_period_three :
    step^[3] zeroConfig = zeroConfig ∧
      ∀ q : ℕ, 0 < q → q < 3 → step^[q] zeroConfig ≠ zeroConfig := by
  refine ⟨rfl, ?_⟩
  intro q hpos hlt
  have hphase : q = 1 ∨ q = 2 := by omega
  rcases hphase with rfl | rfl
  · intro heq
    have hcurrent : true = false := congrArg (fun s : Config => s.2 0) heq
    cases hcurrent
  · intro heq
    have hpast : true = false := congrArg (fun s : Config => s.1 0) heq
    cases hpast

private theorem zero_current (n : ℕ) (i : ℤ) :
    (step^[n] zeroConfig).2 i = (n % 3 == 1) := by
  have hphase : step^[n] zeroConfig = step^[n % 3] zeroConfig := calc
    step^[n] zeroConfig = step^[n % 3 + 3 * (n / 3)] zeroConfig :=
      congrArg (fun k : ℕ => step^[k] zeroConfig) (Nat.mod_add_div n 3).symm
    _ = step^[n % 3] zeroConfig := by
      rw [Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed zero_period_three.1]
  rw [hphase]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize n % 3 = r at hlt ⊢
  have hrs : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrs with rfl | rfl | rfl <;> rfl

/-- At time n, the two layers agree with the uniform orbit outside the original bound plus n. -/
private theorem finite_propagation (s : Config) (M : ℤ)
    (hM : ∀ i : ℤ, i < -M ∨ M < i → s.1 i = false ∧ s.2 i = false)
    (n : ℕ) (i : ℤ) (hi : i < -(M + (n : ℤ)) ∨ M + (n : ℤ) < i) :
    (step^[n] s).1 i = (step^[n] zeroConfig).1 i ∧
      (step^[n] s).2 i = (step^[n] zeroConfig).2 i := by
  induction n generalizing i with
  | zero =>
    exact hM i (by omega)
  | succ n ih =>
    have hcenter := ih i (by omega)
    have hleft := ih (i - 1) (by omega)
    have hright := ih (i + 1) (by omega)
    constructor
    · simpa only [past_at_succ] using hcenter.2
    · rw [current_at_succ s n, current_at_succ zeroConfig n,
        hcenter.1, hcenter.2, hleft.2, hright.2]

/-- The current layer at the eighteen times represented by Fin 18. -/
private def column (s : Config) (i : ℤ) (t : Fin 18) : Bool :=
  (step^[t.val] s).2 i

private theorem current_seventeen_eq_past (s : Config) (h18 : step^[18] s = s) :
    (step^[17] s).2 = s.1 :=
  (past_at_succ s 17).symm.trans (congrArg Prod.fst h18)

private theorem column_cyclic (s : Config) (h18 : step^[18] s = s)
    (i : ℤ) (t : Fin 18) :
    Bool.xor (column s i (t + 17)) (column s i (t + 1)) =
      (!(column s i t) || (column s (i - 1) t && !(column s (i + 1) t))) := by
  have ht : t.val < 18 := t.isLt
  have hprev : column s i (t + 17) = (step^[t.val] s).1 i := by
    change (step^[(t.val + 17) % 18] s).2 i = _
    by_cases h : t.val = 0
    · rw [h]
      exact congrFun (current_seventeen_eq_past s h18) i
    · have hindex : (t.val + 17) % 18 + 1 = t.val := by omega
      exact (congrFun (past_at_succ s ((t.val + 17) % 18)) i).symm.trans
        (congrArg (fun n : ℕ => (step^[n] s).1 i) hindex)
  have hnext : column s i (t + 1) = (step^[t.val + 1] s).2 i := by
    change (step^[(t.val + 1) % 18] s).2 i = _
    by_cases h : t.val = 17
    · rw [h]
      exact (congrArg (fun q : Config => q.2 i) h18).symm
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 18)]
  rw [hprev, hnext, current_at_succ]
  simp only [column, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem column_background_tails (s : Config) (hs : FiniteConfig s) :
    ∃ M : ℤ, ∀ i : ℤ, i < -M ∨ M < i →
      column s i = (fun t : Fin 18 => t.val % 3 == 1) := by
  obtain ⟨M, hM⟩ := hs
  refine ⟨M + 17, ?_⟩
  intro i hi
  funext t
  have ht : t.val < 18 := t.isLt
  exact (finite_propagation s M hM t.val i (by omega)).2.trans (zero_current t.val i)

private theorem iterate_six_eq_of_column_invariant (s : Config) (h18 : step^[18] s = s)
    (h : ∀ (i : ℤ) (t : Fin 18), column s i (t + 6) = column s i t) :
    step^[6] s = s := by
  apply Prod.ext
  · rw [past_at_succ s 5]
    funext i
    calc
      (step^[5] s).2 i = column s i ((17 : Fin 18) + 6) := rfl
      _ = column s i 17 := h i 17
      _ = s.1 i := congrFun (current_seventeen_eq_past s h18) i
  · funext i
    exact h i 0

/-- The union of the two initial supports is finite exactly when both layers
vanish beyond a common spatial bound. -/
private theorem finite_support_iff (s : Config) :
    Set.Finite {i : ℤ | s.1 i = true ∨ s.2 i = true} ↔ FiniteConfig s := by
  constructor
  · intro h
    obtain ⟨lo, hlo⟩ := h.bddBelow
    obtain ⟨hi, hhi⟩ := h.bddAbove
    refine ⟨max (-lo) hi, ?_⟩
    intro i houtside
    have hnot : i ∉ {j : ℤ | s.1 j = true ∨ s.2 j = true} := by
      intro hin
      have hl := hlo hin
      have hu := hhi hin
      change lo ≤ i at hl
      change i ≤ hi at hu
      have hleft := le_max_left (-lo) hi
      have hright := le_max_right (-lo) hi
      omega
    change ¬ (s.1 i = true ∨ s.2 i = true) at hnot
    simpa only [not_or, Bool.not_eq_true] using hnot
  · rintro ⟨M, hM⟩
    refine (Set.finite_Icc (a := -M) (b := M)).subset ?_
    intro i hin
    change s.1 i = true ∨ s.2 i = true at hin
    change -M ≤ i ∧ i ≤ M
    by_contra h
    have houtside : i < -M ∨ M < i := by omega
    obtain ⟨hPast, hCurrent⟩ := hM i houtside
    simp [hPast, hCurrent] at hin

/-- The local relation for an 18-periodic time column. -/
private def Cyclic (C : ℤ → Fin 18 → Bool) : Prop :=
  ∀ i t, Bool.xor (C i (t + 17)) (C i (t + 1)) =
    (!(C i t) || (C (i - 1) t && !(C (i + 1) t)))

private def SixPeriodic (c : Fin 18 → Bool) : Prop :=
  ∀ t, c (t + 6) = c t

private theorem periodicOfRightTail
    (window : ∀ (C : ℤ → Fin 18 → Bool), Cyclic C → ∀ i,
      SixPeriodic (C (i + 1)) → SixPeriodic (C (i + 2)) → SixPeriodic (C i))
    (C : ℤ → Fin 18 → Bool) (hC : Cyclic C)
    (M : ℤ) (hM : ∀ i : ℤ, M < i → C i = fun t : Fin 18 => t.val % 3 == 1) :
    ∀ i, SixPeriodic (C i) := by
  have bkg : SixPeriodic (fun t : Fin 18 => t.val % 3 == 1) := by
    unfold SixPeriodic
    decide
  have extend (n : ℕ) : ∀ i : ℤ, M + 1 - (n : ℤ) ≤ i → SixPeriodic (C i) := by
    induction n with
    | zero =>
      intro i hi
      rw [hM i (by omega)]
      exact bkg
    | succ n ih =>
      intro i hi
      exact window C hC i (ih (i + 1) (by omega)) (ih (i + 2) (by omega))
  intro i
  exact extend (M + 1 - i).toNat i (by omega)

private theorem disproofFromWindow
    (window : ∀ (C : ℤ → Fin 18 → Bool), Cyclic C → ∀ i,
      SixPeriodic (C (i + 1)) → SixPeriodic (C (i + 2)) → SixPeriodic (C i)) :
    ¬ wishpool_target_prop := by
  intro h
  obtain ⟨_, s, hfinite, h18, hleast⟩ := h
  change step^[18] s = s at h18
  obtain ⟨M, hM⟩ := column_background_tails s ((finite_support_iff s).mp hfinite)
  have cols := periodicOfRightTail window (column s) (column_cyclic s h18) M
    (fun i hi => hM i (.inr hi))
  exact hleast 6 (by decide) (by decide) (iterate_six_eq_of_column_invariant s h18 cols)

private def cyclicTime (t : Fin 18) (shift : ℤ) : Fin 18 :=
  ⟨(((t.val : ℤ) + shift) % 18).toNat, by omega⟩

private theorem cyclicTime_add (t : Fin 18) (x : ℤ) (k : ℕ) (hk : k < 18) :
    cyclicTime t (x + (k : ℤ)) = cyclicTime t x + ⟨k, hk⟩ := by
  apply Fin.ext
  simp only [cyclicTime, Fin.val_add]
  omega

private theorem cyclicTime_sub (t : Fin 18) (x : ℤ) :
    cyclicTime t (x - 1) = cyclicTime t x + 17 := by
  change cyclicTime t (x - 1) = cyclicTime t x + ⟨17, by decide⟩
  rw [← cyclicTime_add t x 17 (by decide)]
  apply Fin.ext
  simp only [cyclicTime]
  omega

private theorem cyclicTime_zero (t : Fin 18) : cyclicTime t 0 = t := by
  apply Fin.ext
  simp only [cyclicTime]
  omega

private theorem sixReduction (c : Fin 18 → Bool) (h : SixPeriodic c)
    (t : Fin 18) (x : ℤ) : c (cyclicTime t (x % 6)) = c (cyclicTime t x) := by
  let y := x % 6
  have cases : x % 18 = y ∨ x % 18 = y + 6 ∨ x % 18 = y + 12 := by
    dsimp [y]
    omega
  rcases cases with ha | hb | hc
  · congr 1
    apply Fin.ext
    simp only [cyclicTime]
    omega
  · have he : cyclicTime t x = cyclicTime t (y+6) := by
      apply Fin.ext
      simp only [cyclicTime]
      omega
    have h6 : cyclicTime t (y + 6) = cyclicTime t y + 6 := cyclicTime_add t y 6 (by decide)
    rw [he, h6]
    exact (h _).symm
  · have he : cyclicTime t x = cyclicTime t ((y+6)+6) := by
      apply Fin.ext
      simp only [cyclicTime]
      omega
    have h6 : ∀ w : ℤ, cyclicTime t (w + 6) = cyclicTime t w + 6 :=
      fun w => cyclicTime_add t w 6 (by decide)
    rw [he, h6, h (cyclicTime t (y+6)), h6, h]

private theorem window
    (C : ℤ → Fin 18 → Bool) (hC : Cyclic C) (i : ℤ)
    (he : SixPeriodic (C (i + 1))) (hf : SixPeriodic (C (i + 2))) :
    SixPeriodic (C i) := by
  intro t
  by_contra differ
  let z (j : ℕ) : Bool := C (i + (((j - 1) / 18 : ℕ) : ℤ) - 3)
    (cyclicTime t (((j - 1) % 18 : ℕ) : ℤ))
  have zEq (col : ℕ) (x : ℤ) (hc : col ≤ 5) :
      z (variableIndex col x) = C (i + (col : ℤ) - 3) (cyclicTime t x) := by
    unfold variableIndex z
    let m : ℤ := if col ≥ 4 then 6 else 18
    have hm : m = 6 ∨ m = 18 := by dsimp [m]; split <;> simp
    have hx : 0 ≤ x % m ∧ x % m < 18 := by
      rcases hm with h | h <;> rw [h] <;> omega
    have idx : (1 + col * 18 + (x % m).toNat - 1) / 18 = col := by omega
    have tm : (1 + col * 18 + (x % m).toNat - 1) % 18 = (x % m).toNat := by omega
    change C (i + ((((1 + col * 18 + (x % m).toNat - 1) / 18 : ℕ)) : ℤ) - 3)
      (cyclicTime t ((((1 + col * 18 + (x % m).toNat - 1) % 18 : ℕ)) : ℤ)) = _
    rw [idx, tm, Int.toNat_of_nonneg hx.1]
    by_cases hb : col ≥ 4
    · have hh : col = 4 ∨ col = 5 := by omega
      rcases hh with rfl | rfl
      · change C (i + 4 - 3) (cyclicTime t (x % 6))  = C (i + 4 - 3) (cyclicTime t x)
        rw [show i + 4 - 3 = i+1 by omega]
        exact sixReduction _ he t x
      · change C (i + 5 - 3) (cyclicTime t (x % 6))  = C (i + 5 - 3) (cyclicTime t x)
        rw [show i + 5 - 3 = i+2 by omega]
        exact sixReduction _ hf t x
    · have hmod : m = 18 := by simp [m, hb]
      rw [hmod]
      congr 1
      apply Fin.ext
      simp only [cyclicTime]
      omega
  have tNext (x : ℤ) : cyclicTime t (x + 1) = cyclicTime t x + 1 :=
    cyclicTime_add t x 1 (by decide)
  have transition (col : ℕ) (hc1 : 1 ≤ col) (hc2 : col ≤ 4) (x : ℤ) :
      Bool.xor (z (variableIndex col (x - 1))) (z (variableIndex col (x + 1))) =
      (!(z (variableIndex col x)) ||
        (z (variableIndex (col - 1) x) && !(z (variableIndex (col + 1) x)))) := by
    rw [zEq _ _ (by omega), zEq _ _ (by omega), zEq _ _ (by omega),
      zEq _ _ (by omega), zEq _ _ (by omega), cyclicTime_sub,
      tNext]
    rw [show i + (↑(col-1) : ℤ) - 3 = i + (col : ℤ) - 3 - 1 by omega,
      show i + (↑(col+1) : ℤ) - 3 = i + (col : ℤ) - 3 + 1 by omega]
    exact hC _ _
  have outer (col : ℕ) (hc : col ≤ 5) (x : ℤ) :
      z (variableIndex col x) ||
        Bool.xor (z (variableIndex col (x - 1))) (z (variableIndex col (x + 1))) = true := by
    rw [zEq _ _ hc, zEq _ _ hc, zEq _ _ hc, cyclicTime_sub,
      tNext]
    rw [hC]
    cases C (i + (col : ℤ) - 3) (cyclicTime t x) <;> rfl
  apply windowContradiction z (outer 0 (by decide)) (outer 5 (by decide))
    (transition 1 (by decide) (by decide)) (transition 2 (by decide) (by decide))
    (transition 3 (by decide) (by decide)) (transition 4 (by decide) (by decide))
  change z (variableIndex 3 0) ≠ z (variableIndex 3 6)
  rw [zEq _ _ (by decide), zEq _ _ (by decide)]
  have h6 : cyclicTime t 6 = t + 6 := by
    have hv : cyclicTime t (0 + 6) = cyclicTime t 0 + 6 := cyclicTime_add t 0 6 (by decide)
    simpa only [zero_add, cyclicTime_zero] using hv
  change C (i + 3 - 3) (cyclicTime t 0) ≠ C (i + 3 - 3) (cyclicTime t 6)
  rw [h6, cyclicTime_zero, show i + (3 : ℤ) - 3 = i by omega]
  exact Ne.symm differ

theorem wishpool_disproof : ¬ wishpool_target_prop := disproofFromWindow window
