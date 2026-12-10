import Mathlib

/-!
The six-column certificate uses the eight clauses in `ruleClauses` for
each interior update. The columns with indices 4 and 5 repeat after six
time steps. The clauses for the outer columns follow from the update at
a zero bit. The last two input clauses assert disagreement of the center
column at times 0 and 6.

Each derived clause follows by assuming its literals false, propagating
the stated input clauses, and deriving a contradiction. All such steps
are kernel-checked propositions.
-/

private theorem ruleClauses (p q a b c : Bool)
    (h : Bool.xor p q = (!b || (a && !c))) :
    ((b = true) ∨ (p = true) ∨ (q = true)) ∧
    ((b = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) ∧
    ((c = true) ∨ (p = true) ∨ (q = true) ∨ ¬ (a = true)) ∧
    ((a = true) ∨ (p = true) ∨ ¬ (b = true) ∨ ¬ (q = true)) ∧
    ((a = true) ∨ (q = true) ∨ ¬ (b = true) ∨ ¬ (p = true)) ∧
    ((c = true) ∨ ¬ (a = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) ∧
    ((p = true) ∨ ¬ (b = true) ∨ ¬ (c = true) ∨ ¬ (q = true)) ∧
    ((q = true) ∨ ¬ (b = true) ∨ ¬ (c = true) ∨ ¬ (p = true)) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases c <;> simp_all

private theorem endClauses (p b q : Bool)
    (h : b || Bool.xor p q = true) :
    ((b = true) ∨ (p = true) ∨ (q = true)) ∧
    ((b = true) ∨ ¬ (p = true) ∨ ¬ (q = true)) := by
  cases p <;> cases b <;> cases q <;> simp_all

private theorem differenceClauses (p q : Bool) (h : p ≠ q) :
    ((p = true) ∨ (q = true)) ∧ (¬ (p = true) ∨ ¬ (q = true)) := by
  cases p <;> cases q <;> simp_all

def variableIndex (column : ℕ) (t : ℤ) : ℕ :=
  1 + column * 18 + (t % (if column ≥ 4 then 6 else 18)).toNat

private theorem derive627 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c28 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 72 = true))
    (c64 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 55 = true))
    (c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true))
    (c136 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 57 = true))
    (c172 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 58 = true))
    (c208 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 59 = true))
    : ¬ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [neg0, neg4, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c28
  have unit57 : (z 57 = true) := by
    simpa only [unit56, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c64
  have unit58 : (z 58 = true) := by
    simpa only [unit57, neg3, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c100
  have unit59 : (z 59 = true) := by
    simpa only [unit58, neg5, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c136
  have unit60 : (z 60 = true) := by
    simpa only [unit59, neg6, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c172
  simpa only [unit61, unit60, neg7, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c208

private theorem derive628 (z : ℕ → Bool)
    (c627 : ¬ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c99 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 58 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c207 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 61 = true))
    : ¬ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg0, neg1, neg3, neg4, neg5, neg6, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c627
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit56, unit57, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c99
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit60 : (z 60 = true) := by
    simpa only [unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  simpa only [unit59, unit60, neg2, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c207

private theorem derive629 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c63 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 57 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit55, unit56, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c63
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit57, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit59 : (z 59 = true) := by
    simpa only [unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit58, unit59, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  simpa only [unit60, unit59, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202

private theorem derive630 (z : ℕ → Bool)
    (c628 : ¬ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 77 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c27 : (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 56 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c135 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 59 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    : ¬ (z 74 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit72 : ¬ (z 72 = true) := by
    simpa only [neg0, neg2, neg3, neg4, neg5, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c628
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit72, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit72, unit55, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c27
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit57, unit58, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c135
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  simpa only [unit60, unit59, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201

private theorem derive631 (z : ℕ → Bool)
    (c179 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 78 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c143 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 77 = true))
    (c36 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 78 = true))
    (c630 : ¬ (z 74 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit76 : (z 76 = true) := by
    simpa only [neg0, neg4, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c179
  have unit73 : (z 73 = true) := by
    simpa only [neg1, neg5, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  have unit75 : (z 75 = true) := by
    simpa only [unit76, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c143
  have unit74 : (z 74 = true) := by
    simpa only [unit73, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c36
  simpa only [unit74, neg0, neg1, unit75, unit73, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c630

private theorem derive633 (z : ℕ → Bool)
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c605 : (z 36 = true) ∨ (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 53 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c469 : (z 32 = true) ∨ (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 49 = true))
    (c565 : (z 34 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 36 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c492 : (z 33 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 34 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c429 : (z 30 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 32 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c395 : (z 29 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 31 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c361 : (z 28 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 30 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    : ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 50 = true) ∨ (z 44 = true) ∨ ¬ (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 49 = true) ∨ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg9, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit21 : (z 21 = true) := by
    simpa only [unit38, neg8, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c88
  have unit48 : (z 48 = true) := by
    simpa only [neg4, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c398
  have unit35 : (z 35 = true) := by
    simpa only [neg7, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit51 : ¬ (z 51 = true) := by
    simpa only [neg7, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c534
  have unit36 : (z 36 = true) := by
    simpa only [neg9, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c605
  have unit19 : (z 19 = true) := by
    simpa only [unit36, neg1, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit32 : (z 32 = true) := by
    simpa only [unit51, neg2, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c469
  have unit34 : (z 34 = true) := by
    simpa only [unit35, neg0, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c565
  have unit20 : (z 20 = true) := by
    simpa only [unit19, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit33 : (z 33 = true) := by
    simpa only [unit32, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c492
  have unit22 : (z 22 = true) := by
    simpa only [unit21, neg8, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit31 : (z 31 = true) := by
    simpa only [unit32, neg2, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c463
  have unit23 : (z 23 = true) := by
    simpa only [unit22, neg10, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit30 : (z 30 = true) := by
    simpa only [unit31, neg6, unit32, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c429
  have unit24 : (z 24 = true) := by
    simpa only [unit23, neg11, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit29 : (z 29 = true) := by
    simpa only [unit30, unit48, unit31, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c395
  have unit43 : ¬ (z 43 = true) := by
    simpa only [neg12, unit24, neg11, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit28 : (z 28 = true) := by
    simpa only [unit29, neg4, unit30, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c361
  have unit45 : (z 45 = true) := by
    simpa only [neg3, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261
  simpa only [neg5, unit28, unit45, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334

private theorem derive634 (z : ℕ → Bool)
    (c603 : (z 72 = true) ∨ (z 53 = true) ∨ (z 37 = true) ∨ ¬ (z 36 = true))
    (c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true))
    (c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true))
    (c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    : (z 53 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 49 = true) ∨ (z 52 = true) ∨ (z 68 = true) ∨ (z 37 = true) ∨ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit36 : ¬ (z 36 = true) := by
    simpa only [neg6, neg0, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c603
  have unit51 : (z 51 = true) := by
    simpa only [neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c533
  have unit33 : (z 33 = true) := by
    simpa only [neg3, unit51, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c503
  have unit32 : ¬ (z 32 = true) := by
    simpa only [neg4, neg2, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c470
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit32, unit33, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c497
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit34, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  simpa only [unit35, unit34, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559

private theorem derive635 (z : ℕ → Bool)
    (c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true))
    (c569 : (z 71 = true) ∨ (z 52 = true) ∨ (z 54 = true) ∨ ¬ (z 35 = true))
    (c52 : (z 20 = true) ∨ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 39 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    : (z 54 = true) ∨ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ (z 71 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit38 : (z 38 = true) := by
    simpa only [neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c13
  have unit35 : ¬ (z 35 = true) := by
    simpa only [neg6, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c569
  have unit20 : (z 20 = true) := by
    simpa only [neg3, unit38, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c52
  have unit21 : ¬ (z 21 = true) := by
    simpa only [neg5, unit38, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit21, unit20, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  simpa only [unit36, unit35, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593

private theorem derive636 (z : ℕ → Bool)
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c443 : (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 66 = true))
    (c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c438 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 48 = true))
    (c634 : (z 53 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 49 = true) ∨ (z 52 = true) ∨ (z 68 = true) ∨ (z 37 = true) ∨ (z 72 = true))
    (c633 : ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 50 = true) ∨ (z 44 = true) ∨ ¬ (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 49 = true) ∨ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    : (z 64 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 67 = true) ∨ (z 52 = true) ∨ (z 68 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit62 : (z 62 = true) := by
    simpa only [neg10, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg0, neg13, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c310
  have unit65 : (z 65 = true) := by
    simpa only [neg0, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg12, neg10, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit66 : (z 66 = true) := by
    simpa only [unit65, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit47 : (z 47 = true) := by
    simpa only [neg0, unit65, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit49 : (z 49 = true) := by
    simpa only [neg4, neg2, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c443
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c398
  have unit50 : (z 50 = true) := by
    simpa only [unit49, neg2, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c438
  have unit53 : (z 53 = true) := by
    simpa only [unit50, unit49, neg3, neg4, neg6, neg11, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c634
  simpa only [unit53, neg1, unit50, unit44, unit47, neg0, unit49, neg3, neg5, neg6, neg7, neg8, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c633

private theorem derive637 (z : ℕ → Bool)
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c635 : (z 54 = true) ∨ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ (z 71 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c636 : (z 64 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 67 = true) ∨ (z 52 = true) ∨ (z 68 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    : (z 69 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit59 : (z 59 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit42 : (z 42 = true) := by
    simpa only [neg5, unit59, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit62 : (z 62 = true) := by
    simpa only [neg7, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit55 : (z 55 = true) := by
    simpa only [neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg8, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit68 : ¬ (z 68 = true) := by
    simpa only [neg0, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit52 : ¬ (z 52 = true) := by
    simpa only [neg11, neg0, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c543
  have unit67 : (z 67 = true) := by
    simpa only [unit68, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit54 : (z 54 = true) := by
    simpa only [unit52, neg1, neg2, neg3, neg4, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c635
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg2, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit21 : (z 21 = true) := by
    simpa only [unit38, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c88
  have unit64 : (z 64 = true) := by
    simpa only [unit54, unit67, unit52, unit68, neg1, neg2, neg3, neg5, neg6, neg7, neg8, neg9, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c636
  have unit63 : (z 63 = true) := by
    simpa only [unit62, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit44 : (z 44 = true) := by
    simpa only [neg7, unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit25 : ¬ (z 25 = true) := by
    simpa only [neg7, unit42, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg6, neg5, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit23 : (z 23 = true) := by
    simpa only [unit24, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  simpa only [unit24, unit23, neg5, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156

private theorem derive638 (z : ℕ → Bool)
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c302 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 44 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c368 : (z 65 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    : ¬ (z 64 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit62 : (z 62 = true) := by
    simpa only [neg5, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit63 : (z 63 = true) := by
    simpa only [unit62, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit44 : (z 44 = true) := by
    simpa only [neg5, unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272
  have unit43 : (z 43 = true) := by
    simpa only [neg2, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit25 : ¬ (z 25 = true) := by
    simpa only [neg5, neg2, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg4, neg3, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit63, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c302
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit47 : (z 47 = true) := by
    simpa only [unit46, neg0, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg6, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit25, unit26, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit66 : ¬ (z 66 = true) := by
    simpa only [neg7, unit47, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit49 : (z 49 = true) := by
    simpa only [unit66, unit67, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit29 : (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c398
  simpa only [unit65, unit29, unit46, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c368

private theorem derive639 (z : ℕ → Bool)
    (c478 : (z 74 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c505 : (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 52 = true))
    (c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c465 : (z 50 = true) ∨ (z 49 = true) ∨ (z 51 = true))
    : ¬ (z 67 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ (z 74 = true) ∨ (z 73 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit50 : ¬ (z 50 = true) := by
    simpa only [neg5, neg0, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c478
  have unit66 : (z 66 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit50, neg4, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c505
  have unit49 : ¬ (z 49 = true) := by
    simpa only [neg6, unit66, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c444
  simpa only [unit50, unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c465

private theorem derive640 (z : ℕ → Bool)
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true))
    (c262 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c331 : (z 64 = true) ∨ (z 45 = true) ∨ (z 47 = true) ∨ ¬ (z 28 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg6, neg5, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit25 : (z 25 = true) := by
    simpa only [neg2, neg0, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c231
  have unit45 : ¬ (z 45 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c262
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit28 : ¬ (z 28 = true) := by
    simpa only [neg3, unit45, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c331
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  simpa only [unit27, unit26, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287

private theorem derive641 (z : ℕ → Bool)
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true))
    (c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c605 : (z 36 = true) ∨ (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 53 = true))
    (c599 : (z 35 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 19 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    : ¬ (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 41 = true) ∨ (z 71 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit22 : (z 22 = true) := by
    simpa only [neg0, neg8, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit21 : (z 21 = true) := by
    simpa only [unit22, neg6, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit20 : (z 20 = true) := by
    simpa only [unit21, neg4, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg7, unit21, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit54 : (z 54 = true) := by
    simpa only [neg5, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c13
  have unit35 : ¬ (z 35 = true) := by
    simpa only [neg9, neg3, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c572
  have unit36 : (z 36 = true) := by
    simpa only [neg5, unit54, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c605
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit35, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c599
  simpa only [unit19, unit36, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6

private theorem derive642 (z : ℕ → Bool)
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c23 : (z 73 = true) ∨ (z 72 = true) ∨ (z 56 = true) ∨ ¬ (z 37 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c637 : (z 69 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c513 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 70 = true))
    (c638 : ¬ (z 64 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c639 : ¬ (z 67 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ (z 74 = true) ∨ (z 73 = true))
    (c412 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 65 = true))
    (c476 : (z 50 = true) ∨ (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 69 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c540 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 51 = true))
    (c640 : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    (c641 : ¬ (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 41 = true) ∨ (z 71 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true))
    (c297 : (z 63 = true) ∨ (z 44 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c333 : (z 28 = true) ∨ (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 45 = true))
    : (z 57 = true) ∨ ¬ (z 58 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit59 : (z 59 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit41 : (z 41 = true) := by
    simpa only [neg2, unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit62 : (z 62 = true) := by
    simpa only [neg3, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit55 : (z 55 = true) := by
    simpa only [neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg4, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg5, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit75 : (z 75 = true) := by
    simpa only [unit76, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit40 : (z 40 = true) := by
    simpa only [neg0, neg1, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit37 : ¬ (z 37 = true) := by
    simpa only [neg5, neg4, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c23
  have unit39 : (z 39 = true) := by
    simpa only [unit40, neg1, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit69 : (z 69 = true) := by
    simpa only [unit39, unit37, unit40, neg0, unit41, neg2, neg3, neg4, unit74, unit75, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c637
  have unit52 : (z 52 = true) := by
    simpa only [unit71, unit70, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit75, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c513
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit68, unit42, unit41, neg2, neg3, unit76, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c638
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit64, unit75, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c310
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, neg3, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit65, unit68, unit52, unit69, unit74, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c639
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit67, neg7, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c412
  have unit50 : (z 50 = true) := by
    simpa only [unit67, unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c476
  have unit47 : ¬ (z 47 = true) := by
    simpa only [neg6, unit64, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit51 : (z 51 = true) := by
    simpa only [unit50, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  have unit53 : (z 53 = true) := by
    simpa only [unit52, unit70, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c540
  have unit43 : ¬ (z 43 = true) := by
    simpa only [unit47, unit44, unit64, unit42, unit41, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c640
  have unit24 : (z 24 = true) := by
    simpa only [unit43, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit24, unit53, unit52, unit39, unit37, unit40, neg0, unit41, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c641
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit26, unit27, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c293
  have unit46 : (z 46 = true) := by
    simpa only [unit63, unit44, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c297
  simpa only [unit28, unit47, unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c333

private theorem derive643 (z : ℕ → Bool)
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c24 : (z 37 = true) ∨ (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 56 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c85 : (z 39 = true) ∨ (z 38 = true) ∨ (z 40 = true))
    : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit56 : (z 56 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg4, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c62
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg5, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit37 : (z 37 = true) := by
    simpa only [neg3, neg2, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c24
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit38, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  simpa only [unit39, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c85

private theorem derive644 (z : ℕ → Bool)
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c294 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 26 = true))
    (c298 : (z 27 = true) ∨ (z 44 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 46 = true))
    : (z 25 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ (z 24 = true) ∨ ¬ (z 45 = true) ∨ (z 44 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 71 = true) ∨ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit70 : (z 70 = true) := by
    simpa only [neg11, neg12, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit23 : (z 23 = true) := by
    simpa only [neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit26 : (z 26 = true) := by
    simpa only [neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit22 : (z 22 = true) := by
    simpa only [neg6, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit20 : (z 20 = true) := by
    simpa only [neg6, neg7, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg9, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit36 : (z 36 = true) := by
    simpa only [unit19, neg10, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg12, unit36, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, neg11, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit66 : (z 66 = true) := by
    simpa only [neg1, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit47 : (z 47 = true) := by
    simpa only [neg2, neg1, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit28 : ¬ (z 28 = true) := by
    simpa only [neg2, neg4, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit46 : (z 46 = true) := by
    simpa only [neg4, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c330
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit28, neg4, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c294
  simpa only [unit27, neg5, neg4, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c298

private theorem derive645 (z : ℕ → Bool)
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c89 : (z 21 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    (c195 : (z 60 = true) ∨ (z 41 = true) ∨ (z 43 = true) ∨ ¬ (z 24 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c644 : (z 25 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ (z 24 = true) ∨ ¬ (z 45 = true) ∨ (z 44 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 71 = true) ∨ (z 72 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c599 : (z 35 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 19 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c443 : (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 66 = true))
    (c466 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true))
    (c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    : (z 43 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit42 : (z 42 = true) := by
    simpa only [neg5, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit21 : (z 21 = true) := by
    simpa only [neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c89
  have unit55 : (z 55 = true) := by
    simpa only [neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit54 : (z 54 = true) := by
    simpa only [neg4, unit55, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit62 : (z 62 = true) := by
    simpa only [neg7, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg8, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg0, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit45 : (z 45 = true) := by
    simpa only [unit44, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg6, neg5, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c195
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit44, neg7, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit25 : (z 25 = true) := by
    simpa only [unit65, unit64, unit24, unit45, unit44, unit21, neg2, unit54, neg3, neg4, unit71, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c644
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit24, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit22 : (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit20 : (z 20 = true) := by
    simpa only [unit21, neg2, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg3, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit36 : (z 36 = true) := by
    simpa only [unit19, neg4, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg8, unit36, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit54, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c599
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c533
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit49 : (z 49 = true) := by
    simpa only [unit68, unit67, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c443
  have unit50 : (z 50 = true) := by
    simpa only [unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c466
  have unit32 : ¬ (z 32 = true) := by
    simpa only [unit68, unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c470
  have unit33 : (z 33 = true) := by
    simpa only [unit52, unit51, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c503
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit32, unit33, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c497
  simpa only [unit34, unit33, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526

private theorem derive646 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c599 : (z 35 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 19 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c443 : (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 66 = true))
    (c466 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true))
    (c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    : ¬ (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 62 = true) ∨ (z 61 = true) ∨ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit54 : (z 54 = true) := by
    simpa only [neg6, unit55, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg9, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit23 : (z 23 = true) := by
    simpa only [neg1, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg8, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit22 : (z 22 = true) := by
    simpa only [neg3, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit44, neg8, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272
  have unit20 : (z 20 = true) := by
    simpa only [neg3, neg4, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg5, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit36 : (z 36 = true) := by
    simpa only [unit19, neg6, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg9, unit36, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit54, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c599
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c533
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit49 : (z 49 = true) := by
    simpa only [unit68, unit67, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c443
  have unit50 : (z 50 = true) := by
    simpa only [unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c466
  have unit32 : ¬ (z 32 = true) := by
    simpa only [unit68, unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c470
  have unit33 : (z 33 = true) := by
    simpa only [unit52, unit51, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c503
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit32, unit33, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c497
  simpa only [unit34, unit33, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526

private theorem derive647 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c89 : (z 21 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true))
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c645 : (z 43 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true))
    (c196 : (z 24 = true) ∨ (z 41 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 43 = true))
    (c646 : ¬ (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 62 = true) ∨ (z 61 = true) ∨ (z 72 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c302 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 44 = true))
    (c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c355 : (z 29 = true) ∨ (z 28 = true) ∨ (z 30 = true))
    (c367 : (z 29 = true) ∨ (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 46 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c432 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true))
    : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit54 : (z 54 = true) := by
    simpa only [neg3, unit55, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit62 : (z 62 = true) := by
    simpa only [neg6, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg7, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit21 : (z 21 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c89
  have unit42 : (z 42 = true) := by
    simpa only [neg4, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit43 : (z 43 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c645
  have unit24 : (z 24 = true) := by
    simpa only [neg4, unit42, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c196
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit42, unit21, neg1, neg2, neg3, unit62, neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c646
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit25, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit44 : (z 44 = true) := by
    simpa only [unit25, unit43, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c231
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit63 : (z 63 = true) := by
    simpa only [neg8, neg6, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit63, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c302
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit26, unit27, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c293
  have unit64 : (z 64 = true) := by
    simpa only [unit63, neg9, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c310
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit64, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c322
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit66 : ¬ (z 66 = true) := by
    simpa only [neg10, unit47, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit30 : (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c355
  have unit48 : (z 48 = true) := by
    simpa only [unit29, unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c367
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg7, unit36, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit66, unit30, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c402
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit49, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c432
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  simpa only [unit69, unit50, unit52, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c501

private theorem derive648 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c643 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c642 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c24 : (z 37 = true) ∨ (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 56 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c56 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 37 = true))
    (c647 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) ∨ (z 41 = true) ∨ (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 77 = true))
    (c125 : (z 22 = true) ∨ (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true))
    (c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c193 : (z 42 = true) ∨ (z 41 = true) ∨ (z 43 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c229 : (z 61 = true) ∨ (z 42 = true) ∨ (z 44 = true) ∨ ¬ (z 25 = true))
    (c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true))
    (c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true))
    (c539 : (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 53 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c505 : (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 52 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c478 : (z 74 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    : (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg2, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg3, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit75 : (z 75 = true) := by
    simpa only [unit76, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit62 : (z 62 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, unit55, neg2, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c643
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit57, neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c642
  have unit41 : ¬ (z 41 = true) := by
    simpa only [neg4, unit58, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit56 : (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  have unit37 : (z 37 = true) := by
    simpa only [neg2, unit55, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c24
  have unit38 : (z 38 = true) := by
    simpa only [unit57, unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit56, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c56
  have unit40 : (z 40 = true) := by
    simpa only [unit39, unit38, unit37, unit41, neg0, neg1, neg2, unit74, unit75, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c647
  have unit22 : (z 22 = true) := by
    simpa only [unit41, unit40, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c125
  have unit42 : ¬ (z 42 = true) := by
    simpa only [unit41, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c158
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c193
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit21, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit44 : (z 44 = true) := by
    simpa only [neg1, unit42, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c229
  have unit53 : (z 53 = true) := by
    simpa only [unit36, unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c604
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit63 : (z 63 = true) := by
    simpa only [unit74, neg1, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit52 : (z 52 = true) := by
    simpa only [unit35, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit64 : (z 64 = true) := by
    simpa only [unit63, unit75, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c310
  have unit69 : (z 69 = true) := by
    simpa only [unit76, unit71, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c543
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit70, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c539
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit64, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit76, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit50 : (z 50 = true) := by
    simpa only [unit51, unit69, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c505
  have unit66 : ¬ (z 66 = true) := by
    simpa only [neg4, unit47, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit74, unit50, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c478
  simpa only [unit66, unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405

private theorem derive649 (z : ℕ → Bool)
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c648 : (z 60 = true) ∨ (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c208 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 59 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true))
    : (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit75 : (z 75 = true) := by
    simpa only [unit76, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit55 : (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit60 : (z 60 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c648
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg0, unit60, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c208
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit56 : (z 56 = true) := by
    simpa only [unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  simpa only [unit58, unit57, unit75, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c100

private theorem derive650 (z : ℕ → Bool)
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    (c92 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 38 = true))
    : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 56 = true) ∨ (z 55 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit75 : (z 75 = true) := by
    simpa only [neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit58 : (z 58 = true) := by
    simpa only [neg0, unit75, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c100
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg5, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit38 : (z 38 = true) := by
    simpa only [neg4, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit41 : ¬ (z 41 = true) := by
    simpa only [neg6, unit58, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c170
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121
  simpa only [unit40, unit39, neg0, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c92

private theorem derive651 (z : ℕ → Bool)
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c85 : (z 39 = true) ∨ (z 38 = true) ∨ (z 40 = true))
    : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit39 : ¬ (z 39 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  simpa only [unit39, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c85

private theorem derive652 (z : ℕ → Bool)
    (c49 : (z 38 = true) ∨ (z 37 = true) ∨ (z 39 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    (c124 : (z 22 = true) ∨ (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c15 : (z 55 = true) ∨ (z 54 = true) ∨ (z 38 = true) ∨ ¬ (z 19 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c367 : (z 29 = true) ∨ (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 46 = true))
    (c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c401 : (z 30 = true) ∨ (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 47 = true))
    (c577 : (z 77 = true) ∨ (z 70 = true) ∨ (z 72 = true) ∨ ¬ (z 53 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c441 : (z 73 = true) ∨ (z 66 = true) ∨ (z 68 = true) ∨ ¬ (z 49 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    : (z 24 = true) ∨ (z 39 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit37 : (z 37 = true) := by
    simpa only [neg6, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c49
  have unit40 : (z 40 = true) := by
    simpa only [neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651
  have unit22 : (z 22 = true) := by
    simpa only [neg1, unit40, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c124
  have unit71 : (z 71 = true) := by
    simpa only [neg8, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit23 : ¬ (z 23 = true) := by
    simpa only [neg0, neg5, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit25 : (z 25 = true) := by
    simpa only [neg0, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit23, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit26 : ¬ (z 26 = true) := by
    simpa only [neg0, unit25, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit45 : (z 45 = true) := by
    simpa only [unit26, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit27, unit28, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c327
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit54 : (z 54 = true) := by
    simpa only [neg7, neg6, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c15
  have unit47 : (z 47 = true) := by
    simpa only [unit46, neg2, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit48 : (z 48 = true) := by
    simpa only [unit29, unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c367
  have unit53 : (z 53 = true) := by
    simpa only [unit36, unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c604
  have unit66 : ¬ (z 66 = true) := by
    simpa only [neg11, unit47, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit49 : (z 49 = true) := by
    simpa only [unit30, unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c401
  have unit70 : (z 70 = true) := by
    simpa only [neg11, neg8, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c577
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit68 : (z 68 = true) := by
    simpa only [neg9, unit66, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c441
  have unit69 : ¬ (z 69 = true) := by
    simpa only [neg10, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  simpa only [unit69, unit68, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508

private theorem derive653 (z : ℕ → Bool)
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c544 : (z 52 = true) ∨ (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 71 = true))
    (c574 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 52 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c17 : (z 19 = true) ∨ (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 54 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    : ¬ (z 70 = true) ∨ (z 69 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 37 = true) ∨ (z 38 = true) ∨ ¬ (z 71 = true) ∨ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit53 : (z 53 = true) := by
    simpa only [neg6, neg5, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit52 : (z 52 = true) := by
    simpa only [neg1, neg0, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c544
  have unit54 : (z 54 = true) := by
    simpa only [unit53, neg5, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c574
  have unit36 : ¬ (z 36 = true) := by
    simpa only [neg6, unit53, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit19 : (z 19 = true) := by
    simpa only [neg4, neg3, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c17
  have unit20 : (z 20 = true) := by
    simpa only [unit19, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  simpa only [unit36, unit19, neg3, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11

private theorem derive654 (z : ℕ → Bool)
    (c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c366 : (z 29 = true) ∨ (z 46 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 48 = true))
    (c362 : (z 30 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 28 = true))
    (c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true))
    : ¬ (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit48 : (z 48 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c398
  have unit30 : ¬ (z 30 = true) := by
    simpa only [neg1, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c402
  have unit29 : (z 29 = true) := by
    simpa only [neg3, neg2, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c366
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit30, unit29, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c362
  simpa only [unit28, neg4, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c322

private theorem derive655 (z : ℕ → Bool)
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c124 : (z 22 = true) ∨ (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true))
    (c49 : (z 38 = true) ∨ (z 37 = true) ∨ (z 39 = true))
    (c652 : (z 24 = true) ∨ (z 39 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true))
    (c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c329 : (z 46 = true) ∨ (z 45 = true) ∨ (z 47 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c654 : ¬ (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c653 : ¬ (z 70 = true) ∨ (z 69 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 37 = true) ∨ (z 38 = true) ∨ ¬ (z 71 = true) ∨ (z 72 = true))
    : (z 39 = true) ∨ (z 63 = true) ∨ (z 62 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit64 : (z 64 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit40 : (z 40 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651
  have unit71 : (z 71 = true) := by
    simpa only [neg9, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit22 : (z 22 = true) := by
    simpa only [neg0, unit40, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c124
  have unit37 : (z 37 = true) := by
    simpa only [neg7, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c49
  have unit24 : (z 24 = true) := by
    simpa only [neg0, unit64, neg3, neg4, neg6, neg7, neg8, neg9, neg10, neg11, neg12, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c652
  have unit23 : (z 23 = true) := by
    simpa only [unit22, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit25 : (z 25 = true) := by
    simpa only [unit24, neg5, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit40, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit26 : (z 26 = true) := by
    simpa only [unit25, neg4, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c226
  have unit27 : (z 27 = true) := by
    simpa only [unit26, neg3, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c260
  have unit45 : ¬ (z 45 = true) := by
    simpa only [neg2, unit26, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit46 : ¬ (z 46 = true) := by
    simpa only [neg1, unit27, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c329
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, neg1, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit66 : ¬ (z 66 = true) := by
    simpa only [neg12, unit47, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit66, unit47, unit46, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c654
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit49, unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit70 : (z 70 = true) := by
    simpa only [unit69, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  simpa only [unit70, unit69, unit21, unit37, neg7, unit71, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c653

private theorem derive656 (z : ℕ → Bool)
    (c649 : (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c207 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 61 = true))
    (c650 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 56 = true) ∨ (z 55 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c59 : (z 74 = true) ∨ (z 55 = true) ∨ (z 57 = true) ∨ ¬ (z 38 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c168 : (z 41 = true) ∨ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c655 : (z 39 = true) ∨ (z 63 = true) ∨ (z 62 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c603 : (z 72 = true) ∨ (z 53 = true) ∨ (z 37 = true) ∨ ¬ (z 36 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true))
    (c577 : (z 77 = true) ∨ (z 70 = true) ∨ (z 72 = true) ∨ ¬ (z 53 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c355 : (z 29 = true) ∨ (z 28 = true) ∨ (z 30 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c399 : (z 66 = true) ∨ (z 47 = true) ∨ (z 49 = true) ∨ ¬ (z 30 = true))
    (c441 : (z 73 = true) ∨ (z 66 = true) ∨ (z 68 = true) ∨ ¬ (z 49 = true))
    : ¬ (z 60 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c649
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit71 : (z 71 = true) := by
    simpa only [neg1, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg2, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg4, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c207
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, neg0, unit56, unit55, unit76, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c650
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit74, unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c59
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit57, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit41 : (z 41 = true) := by
    simpa only [unit58, unit59, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c168
  have unit40 : (z 40 = true) := by
    simpa only [unit41, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit43 : (z 43 = true) := by
    simpa only [unit42, neg0, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg2, unit43, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit74, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit64 : (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit39 : (z 39 = true) := by
    simpa only [unit63, unit62, unit44, unit43, unit42, unit41, unit38, unit55, neg1, neg2, unit76, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c655
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit58, unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit21 : (z 21 = true) := by
    simpa only [unit38, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c88
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c13
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit22, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit24 : (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit53 : (z 53 = true) := by
    simpa only [neg1, unit37, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c603
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit63, unit27, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit26, unit27, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c293
  have unit70 : (z 70 = true) := by
    simpa only [neg3, neg1, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c577
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c330
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, unit63, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c322
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit76, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit30 : (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c355
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit49 : (z 49 = true) := by
    simpa only [unit66, unit47, unit30, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c399
  simpa only [neg2, unit66, unit68, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c441

private theorem derive657 (z : ℕ → Bool)
    (c264 : (z 26 = true) ∨ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 45 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c333 : (z 28 = true) ∨ (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 45 = true))
    (c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true))
    (c361 : (z 28 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 30 = true))
    (c390 : (z 30 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 31 = true))
    (c370 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 46 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c401 : (z 30 = true) ∨ (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 47 = true))
    (c423 : (z 31 = true) ∨ (z 30 = true) ∨ (z 32 = true))
    (c435 : (z 31 = true) ∨ (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 48 = true))
    (c439 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    (c472 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 49 = true))
    (c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    : ¬ (z 45 = true) ∨ ¬ (z 44 = true) ∨ (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ (z 25 = true) ∨ ¬ (z 71 = true) ∨ (z 74 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit26 : (z 26 = true) := by
    simpa only [neg3, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c264
  have unit27 : ¬ (z 27 = true) := by
    simpa only [neg5, unit26, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  have unit46 : (z 46 = true) := by
    simpa only [unit27, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit29 : (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit47 : (z 47 = true) := by
    simpa only [unit28, unit46, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c333
  have unit65 : (z 65 = true) := by
    simpa only [neg8, neg4, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c339
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit28, unit29, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c361
  have unit31 : ¬ (z 31 = true) := by
    simpa only [unit30, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c390
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit65, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c370
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg2, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit49 : (z 49 = true) := by
    simpa only [unit30, unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c401
  have unit32 : (z 32 = true) := by
    simpa only [unit31, unit30, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c423
  have unit50 : (z 50 = true) := by
    simpa only [unit31, unit49, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c435
  have unit68 : (z 68 = true) := by
    simpa only [unit67, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c439
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit31, unit32, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c463
  have unit69 : (z 69 = true) := by
    simpa only [neg7, unit67, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475
  have unit51 : (z 51 = true) := by
    simpa only [unit50, unit68, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c472
  have unit52 : (z 52 = true) := by
    simpa only [unit33, unit51, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c503
  simpa only [neg8, unit52, unit69, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546

private theorem derive658 (z : ℕ → Bool)
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true))
    (c657 : ¬ (z 45 = true) ∨ ¬ (z 44 = true) ∨ (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ (z 25 = true) ∨ ¬ (z 71 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c263 : (z 62 = true) ∨ (z 43 = true) ∨ (z 45 = true) ∨ ¬ (z 26 = true))
    (c329 : (z 46 = true) ∨ (z 45 = true) ∨ (z 47 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c654 : ¬ (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c544 : (z 52 = true) ∨ (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 71 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c574 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 52 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    : ¬ (z 44 = true) ∨ (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit39 : (z 39 = true) := by
    simpa only [neg7, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit71 : (z 71 = true) := by
    simpa only [neg10, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit42 : ¬ (z 42 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit23 : (z 23 = true) := by
    simpa only [unit42, neg6, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c161
  have unit45 : ¬ (z 45 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg5, unit71, neg11, neg12, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c657
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit45, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit62, neg2, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c263
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c329
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit27 : (z 27 = true) := by
    simpa only [unit26, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit24 : (z 24 = true) := by
    simpa only [neg5, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit49 : ¬ (z 49 = true) := by
    simpa only [neg1, unit47, unit46, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c654
  have unit67 : (z 67 = true) := by
    simpa only [neg1, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit22 : (z 22 = true) := by
    simpa only [unit23, neg6, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit49, neg1, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit21 : (z 21 = true) := by
    simpa only [unit22, neg8, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit70 : (z 70 = true) := by
    simpa only [unit69, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit20 : (z 20 = true) := by
    simpa only [unit21, unit39, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit53 : (z 53 = true) := by
    simpa only [neg10, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit52 : (z 52 = true) := by
    simpa only [unit69, unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c544
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg7, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit54 : (z 54 = true) := by
    simpa only [unit53, unit71, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c574
  simpa only [neg9, unit19, unit54, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18

private theorem derive659 (z : ℕ → Bool)
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c658 : ¬ (z 44 = true) ∨ (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c227 : (z 43 = true) ∨ (z 42 = true) ∨ (z 44 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c297 : (z 63 = true) ∨ (z 44 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true))
    (c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c355 : (z 29 = true) ∨ (z 28 = true) ∨ (z 30 = true))
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c439 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c471 : (z 49 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 51 = true))
    (c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true))
    : (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 59 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit39 : (z 39 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit56 : (z 56 = true) := by
    simpa only [neg9, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit37 : (z 37 = true) := by
    simpa only [neg6, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit71 : (z 71 = true) := by
    simpa only [neg10, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg9, neg10, neg11, neg12, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c658
  have unit42 : (z 42 = true) := by
    simpa only [neg1, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c227
  have unit45 : (z 45 = true) := by
    simpa only [unit44, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261
  have unit23 : ¬ (z 23 = true) := by
    simpa only [neg8, neg7, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit24 : (z 24 = true) := by
    simpa only [neg1, unit42, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit26 : ¬ (z 26 = true) := by
    simpa only [neg4, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit27 : (z 27 = true) := by
    simpa only [unit26, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit46 : (z 46 = true) := by
    simpa only [neg2, unit44, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c297
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit26, unit27, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c293
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit47 : (z 47 = true) := by
    simpa only [unit46, neg3, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit65 : (z 65 = true) := by
    simpa only [neg12, neg2, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c339
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c322
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg10, unit36, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg0, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit30 : (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c355
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit53, neg10, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit68 : (z 68 = true) := by
    simpa only [unit67, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c439
  have unit49 : ¬ (z 49 = true) := by
    simpa only [neg0, unit30, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c402
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c533
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit49, unit68, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c471
  simpa only [unit69, unit50, unit52, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c501

private theorem derive660 (z : ℕ → Bool)
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true))
    (c659 : (z 66 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 59 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    : (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ (z 59 = true) ∨ (z 60 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit56 : (z 56 = true) := by
    simpa only [neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit58 : (z 58 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit38 : (z 38 = true) := by
    simpa only [neg5, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit40 : (z 40 = true) := by
    simpa only [neg3, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit43 : ¬ (z 43 = true) := by
    simpa only [neg8, neg4, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c237
  have unit66 : (z 66 = true) := by
    simpa only [unit43, neg0, neg1, neg2, unit41, unit38, unit40, neg3, neg5, neg6, neg7, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c659
  have unit65 : (z 65 = true) := by
    simpa only [neg1, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit47 : ¬ (z 47 = true) := by
    simpa only [neg10, neg1, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit46 : (z 46 = true) := by
    simpa only [neg0, neg1, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit47, unit46, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit45, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  simpa only [unit44, unit43, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261

private theorem derive661 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c660 : (z 63 = true) ∨ ¬ (z 64 = true) ∨ (z 25 = true) ∨ (z 59 = true) ∨ (z 60 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c309 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 64 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true))
    (c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    : ¬ (z 64 = true) ∨ (z 25 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit38 : (z 38 = true) := by
    simpa only [unit55, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit75 : (z 75 = true) := by
    simpa only [neg7, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit63 : (z 63 = true) := by
    simpa only [neg0, neg1, unit59, neg2, unit55, neg4, neg5, neg6, neg7, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c660
  have unit62 : (z 62 = true) := by
    simpa only [unit63, unit75, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c309
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg5, neg3, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit43 : (z 43 = true) := by
    simpa only [neg2, neg3, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c238
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c194
  simpa only [unit44, unit43, neg3, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234

private theorem derive662 (z : ℕ → Bool)
    (c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    : ¬ (z 63 = true) ∨ (z 64 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg1, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c310
  simpa only [unit62, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270

private theorem derive663 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c661 : ¬ (z 64 = true) ∨ (z 25 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c662 : ¬ (z 63 = true) ∨ (z 64 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 75 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true))
    (c273 : (z 44 = true) ∨ (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 61 = true))
    (c233 : (z 42 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 44 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    : (z 25 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit38 : (z 38 = true) := by
    simpa only [unit55, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit75 : (z 75 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit64 : ¬ (z 64 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c661
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit64, neg2, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c662
  have unit62 : (z 62 = true) := by
    simpa only [unit63, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit43 : (z 43 = true) := by
    simpa only [neg1, neg2, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c238
  have unit44 : (z 44 = true) := by
    simpa only [unit63, unit62, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c273
  have unit42 : (z 42 = true) := by
    simpa only [unit43, neg2, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c233
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg1, unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  simpa only [unit24, unit23, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185

private theorem derive664 (z : ℕ → Bool)
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c273 : (z 44 = true) ∨ (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 61 = true))
    (c233 : (z 42 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 44 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c389 : (z 30 = true) ∨ (z 29 = true) ∨ (z 31 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c433 : (z 67 = true) ∨ (z 48 = true) ∨ (z 50 = true) ∨ ¬ (z 31 = true))
    (c602 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c567 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    : ¬ (z 62 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 60 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 61 = true) ∨ (z 74 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit39 : (z 39 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg6, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit41 : (z 41 = true) := by
    simpa only [neg5, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit43 : (z 43 = true) := by
    simpa only [neg6, neg8, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c238
  have unit64 : ¬ (z 64 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit44 : (z 44 = true) := by
    simpa only [neg1, neg0, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c273
  have unit42 : (z 42 = true) := by
    simpa only [unit43, neg8, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c233
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg6, unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit65 : (z 65 = true) := by
    simpa only [unit64, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit45 : (z 45 = true) := by
    simpa only [unit44, neg0, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, neg5, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, neg2, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit22 : (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit23, unit22, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit27, unit28, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c327
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit64, unit28, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit47, unit64, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  have unit31 : (z 31 = true) := by
    simpa only [unit30, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c389
  have unit54 : ¬ (z 54 = true) := by
    simpa only [unit55, unit19, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit50 : (z 50 = true) := by
    simpa only [unit67, unit48, unit31, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c433
  have unit53 : ¬ (z 53 = true) := by
    simpa only [unit54, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c602
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c567
  have unit69 : (z 69 = true) := by
    simpa only [neg9, unit67, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475
  simpa only [neg10, unit52, unit69, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546

private theorem derive665 (z : ℕ → Bool)
    (c477 : (z 50 = true) ∨ (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 67 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c472 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 49 = true))
    (c504 : (z 69 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c537 : (z 34 = true) ∨ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 51 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c531 : (z 33 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 35 = true))
    : ¬ (z 67 = true) ∨ (z 66 = true) ∨ ¬ (z 68 = true) ∨ (z 69 = true) ∨ ¬ (z 52 = true) ∨ (z 53 = true) ∨ ¬ (z 36 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit50 : (z 50 = true) := by
    simpa only [neg3, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c477
  have unit49 : (z 49 = true) := by
    simpa only [neg1, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit51 : (z 51 = true) := by
    simpa only [unit50, neg2, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c472
  have unit33 : ¬ (z 33 = true) := by
    simpa only [neg3, unit50, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c504
  have unit34 : (z 34 = true) := by
    simpa only [neg5, neg4, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c537
  have unit35 : (z 35 = true) := by
    simpa only [unit34, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  simpa only [unit33, unit34, neg4, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c531

private theorem derive666 (z : ℕ → Bool)
    (c665 : ¬ (z 67 = true) ∨ (z 66 = true) ∨ ¬ (z 68 = true) ∨ (z 69 = true) ∨ ¬ (z 52 = true) ∨ (z 53 = true) ∨ ¬ (z 36 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c375 : (z 47 = true) ∨ (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 64 = true))
    (c335 : (z 45 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 47 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c264 : (z 26 = true) ∨ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 45 = true))
    (c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true))
    : (z 66 = true) ∨ ¬ (z 68 = true) ∨ (z 69 = true) ∨ ¬ (z 52 = true) ∨ (z 53 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 64 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10⟩
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c665
  have unit65 : (z 65 = true) := by
    simpa only [neg0, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit46 : (z 46 = true) := by
    simpa only [neg9, neg7, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit47 : (z 47 = true) := by
    simpa only [neg0, unit65, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c375
  have unit45 : (z 45 = true) := by
    simpa only [unit46, neg7, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c335
  have unit27 : ¬ (z 27 = true) := by
    simpa only [neg9, neg6, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit26 : (z 26 = true) := by
    simpa only [neg8, neg6, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c264
  simpa only [unit27, unit26, neg6, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c260

private theorem derive667 (z : ℕ → Bool)
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c602 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c567 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c666 : (z 66 = true) ∨ ¬ (z 68 = true) ∨ (z 69 = true) ∨ ¬ (z 52 = true) ∨ (z 53 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 64 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c397 : (z 48 = true) ∨ (z 47 = true) ∨ (z 49 = true))
    : ¬ (z 44 = true) ∨ ¬ (z 64 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit39 : (z 39 = true) := by
    simpa only [neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit56 : (z 56 = true) := by
    simpa only [neg8, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit37 : (z 37 = true) := by
    simpa only [neg6, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit71 : (z 71 = true) := by
    simpa only [neg9, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit42 : ¬ (z 42 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit23 : (z 23 = true) := by
    simpa only [unit42, neg5, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c161
  have unit24 : (z 24 = true) := by
    simpa only [unit23, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit22 : (z 22 = true) := by
    simpa only [unit23, neg5, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit21 : (z 21 = true) := by
    simpa only [unit22, neg7, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit20 : (z 20 = true) := by
    simpa only [unit21, unit39, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg6, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit54 : ¬ (z 54 = true) := by
    simpa only [neg8, unit19, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit37, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit53 : ¬ (z 53 = true) := by
    simpa only [unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c602
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c567
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit53, neg9, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit69 : ¬ (z 69 = true) := by
    simpa only [neg11, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit66 : (z 66 = true) := by
    simpa only [unit68, unit69, unit52, unit53, unit36, neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c666
  have unit65 : (z 65 = true) := by
    simpa only [neg1, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit47 : ¬ (z 47 = true) := by
    simpa only [neg12, neg1, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c376
  have unit49 : ¬ (z 49 = true) := by
    simpa only [neg10, unit66, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c444
  have unit46 : (z 46 = true) := by
    simpa only [neg3, neg1, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  simpa only [unit48, unit47, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c397

private theorem derive668 (z : ℕ → Bool)
    (c663 : (z 25 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c664 : ¬ (z 62 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 60 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 61 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c667 : ¬ (z 44 = true) ∨ ¬ (z 64 = true) ∨ (z 43 = true) ∨ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) ∨ (z 55 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c227 : (z 43 = true) ∨ (z 42 = true) ∨ (z 44 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    : (z 63 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  have unit25 : (z 25 = true) := by
    simpa only [neg1, neg2, neg3, neg4, neg5, neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c663
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit38 : (z 38 = true) := by
    simpa only [unit55, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit71 : (z 71 = true) := by
    simpa only [neg3, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg0, unit25, unit37, unit38, unit40, neg1, unit71, neg2, neg4, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c664
  have unit43 : ¬ (z 43 = true) := by
    simpa only [neg5, neg1, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c237
  have unit64 : (z 64 = true) := by
    simpa only [neg0, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit64, unit43, neg0, unit25, unit41, unit38, unit40, unit55, neg3, neg5, neg6, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c667
  have unit42 : (z 42 = true) := by
    simpa only [unit43, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c227
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit24 : (z 24 = true) := by
    simpa only [unit43, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  simpa only [unit23, unit24, unit42, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191

private theorem derive669 (z : ℕ → Bool)
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c649 : (z 61 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c656 : ¬ (z 60 = true) ∨ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c668 : (z 63 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true))
    (c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit61 : (z 61 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c649
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : (z 56 = true) := by
    simpa only [unit55, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c656
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit38 : (z 38 = true) := by
    simpa only [unit55, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60
  have unit39 : (z 39 = true) := by
    simpa only [unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit63 : (z 63 = true) := by
    simpa only [unit60, unit61, neg0, unit74, neg1, unit76, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c668
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit43 : (z 43 = true) := by
    simpa only [unit60, unit61, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c238
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c194
  simpa only [unit44, unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234

private theorem derive670 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c99 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 58 = true))
    : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  simpa only [unit56, unit57, neg3, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c99

private theorem derive671 (z : ℕ → Bool)
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c85 : (z 39 = true) ∨ (z 38 = true) ∨ (z 40 = true))
    : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit56 : (z 56 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg4, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c62
  have unit58 : (z 58 = true) := by
    simpa only [neg0, neg5, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c100
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg6, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit41 : (z 41 = true) := by
    simpa only [neg3, neg1, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit40, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  simpa only [unit39, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c85

private theorem derive672 (z : ℕ → Bool)
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    : ¬ (z 58 = true) ∨ ¬ (z 44 = true) ∨ (z 57 = true) ∨ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit59 : (z 59 = true) := by
    simpa only [neg4, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit55 : (z 55 = true) := by
    simpa only [neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit41 : (z 41 = true) := by
    simpa only [neg4, unit59, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit40 : (z 40 = true) := by
    simpa only [neg2, neg0, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit39 : (z 39 = true) := by
    simpa only [unit40, neg0, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit37 : (z 37 = true) := by
    simpa only [unit56, unit55, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit56, unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit38 : (z 38 = true) := by
    simpa only [unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit43 : (z 43 = true) := by
    simpa only [unit42, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit25 : ¬ (z 25 = true) := by
    simpa only [neg3, unit42, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit21 : ¬ (z 21 = true) := by
    simpa only [neg2, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg4, unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit23 : (z 23 = true) := by
    simpa only [unit24, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  simpa only [unit24, unit23, unit41, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156

private theorem derive673 (z : ℕ → Bool)
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c26 : (z 73 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit41 : ¬ (z 41 = true) := by
    simpa only [neg6, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit56 : (z 56 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  have unit37 : ¬ (z 37 = true) := by
    simpa only [neg5, neg4, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c26
  have unit38 : (z 38 = true) := by
    simpa only [neg1, unit56, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit37, unit38, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit40 : ¬ (z 40 = true) := by
    simpa only [unit39, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  simpa only [unit40, unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121

private theorem derive674 (z : ℕ → Bool)
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c670 : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c671 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true))
    (c673 : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c672 : ¬ (z 58 = true) ∨ ¬ (z 44 = true) ∨ (z 57 = true) ∨ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    : (z 60 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit75 : (z 75 = true) := by
    simpa only [neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg0, neg2, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c670
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, unit55, neg0, neg3, unit75, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c671
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit55, neg0, neg2, neg4, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c673
  have unit62 : (z 62 = true) := by
    simpa only [unit61, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit58, unit57, unit61, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c672
  simpa only [unit44, unit61, unit62, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272

private theorem derive675 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c208 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 59 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true))
    : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg0, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c208
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit56 : (z 56 = true) := by
    simpa only [unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  simpa only [unit58, unit57, neg2, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c100

private theorem derive676 (z : ℕ → Bool)
    (c675 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c207 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c99 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 58 = true))
    : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg0, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c675
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg3, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c207
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  simpa only [unit56, unit57, neg2, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c99

private theorem derive677 (z : ℕ → Bool)
    (c631 : ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true))
    (c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c670 : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true))
    (c674 : (z 60 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c615 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 55 = true))
    (c671 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c673 : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c640 : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c465 : (z 50 = true) ∨ (z 49 = true) ∨ (z 51 = true))
    : ¬ (z 78 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 95 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit77 : ¬ (z 77 = true) := by
    simpa only [neg0, neg1, neg3, neg4, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c631
  have unit76 : ¬ (z 76 = true) := by
    simpa only [unit77, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit73 : ¬ (z 73 = true) := by
    simpa only [unit77, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c215
  have unit75 : (z 75 = true) := by
    simpa only [unit76, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c137
  have unit74 : ¬ (z 74 = true) := by
    simpa only [unit73, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit72 : (z 72 = true) := by
    simpa only [unit73, unit77, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit72, unit75, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit60, unit72, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c670
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit60, unit72, unit74, unit73, unit76, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c674
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit71 : (z 71 = true) := by
    simpa only [unit72, neg0, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c615
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, unit55, unit60, unit74, unit75, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c671
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit55, unit60, unit72, unit73, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c673
  have unit41 : (z 41 = true) := by
    simpa only [unit60, unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit40 : (z 40 = true) := by
    simpa only [unit57, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit58, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit37 : (z 37 = true) := by
    simpa only [unit56, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit56, unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit38 : (z 38 = true) := by
    simpa only [unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit77, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit21, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit76, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit43 : (z 43 = true) := by
    simpa only [unit24, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit47 : (z 47 = true) := by
    simpa only [unit43, unit44, unit64, unit42, unit41, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c640
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit66 : (z 66 = true) := by
    simpa only [unit77, unit64, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit70, unit34, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit73, unit66, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c444
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  simpa only [unit50, unit49, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c465

private theorem derive678 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c172 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 58 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c64 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 55 = true))
    : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg1, unit59, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c172
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit56 : (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  simpa only [unit57, unit56, neg2, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c64

private theorem derive679 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c227 : (z 43 = true) ∨ (z 42 = true) ∨ (z 44 = true))
    (c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c52 : (z 20 = true) ∨ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 39 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c297 : (z 63 = true) ∨ (z 44 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true))
    (c370 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 46 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c378 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 64 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c440 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    : (z 44 = true) ∨ (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit61 : (z 61 = true) := by
    simpa only [neg2, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg1, unit74, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c276
  have unit64 : (z 64 = true) := by
    simpa only [neg1, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit43 : ¬ (z 43 = true) := by
    simpa only [unit73, neg2, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c237
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg2, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit39 : (z 39 = true) := by
    simpa only [unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit42 : (z 42 = true) := by
    simpa only [unit43, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c227
  have unit45 : (z 45 = true) := by
    simpa only [neg0, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c261
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit24 : (z 24 = true) := by
    simpa only [unit43, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit37 : (z 37 = true) := by
    simpa only [unit20, unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c52
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit46 : (z 46 = true) := by
    simpa only [neg1, neg0, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c297
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : (z 71 = true) := by
    simpa only [neg4, unit55, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit64, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit65 : (z 65 = true) := by
    simpa only [neg3, neg1, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c339
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit65, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c370
  have unit52 : (z 52 = true) := by
    simpa only [unit35, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit77, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c378
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg4, unit48, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410
  have unit69 : ¬ (z 69 = true) := by
    simpa only [neg3, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit67, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c440
  simpa only [unit68, unit67, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473

private theorem derive680 (z : ℕ → Bool)
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true))
    : ¬ (z 22 = true) ∨ (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit21 : (z 21 = true) := by
    simpa only [neg0, neg3, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  simpa only [neg1, unit21, neg4, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c83

private theorem derive681 (z : ℕ → Bool)
    (c680 : ¬ (z 22 = true) ∨ (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit22 : ¬ (z 22 = true) := by
    simpa only [neg0, neg1, neg3, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c680
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit22, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  simpa only [unit21, neg0, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77

private theorem derive682 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true))
    (c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true))
    (c679 : (z 44 = true) ∨ (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c601 : (z 54 = true) ∨ (z 53 = true) ∨ (z 37 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    (c569 : (z 71 = true) ∨ (z 52 = true) ∨ (z 54 = true) ∨ ¬ (z 35 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c263 : (z 62 = true) ∨ (z 43 = true) ∨ (z 45 = true) ∨ ¬ (z 26 = true))
    (c536 : (z 34 = true) ∨ (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 53 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    (c333 : (z 28 = true) ∨ (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 45 = true))
    (c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true))
    (c370 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 46 = true))
    (c479 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 69 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    : (z 21 = true) ∨ (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit61 : (z 61 = true) := by
    simpa only [neg2, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg2, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit39 : (z 39 = true) := by
    simpa only [unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg1, unit74, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c276
  have unit43 : ¬ (z 43 = true) := by
    simpa only [unit73, neg2, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c237
  have unit44 : (z 44 = true) := by
    simpa only [neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c679
  have unit42 : ¬ (z 42 = true) := by
    simpa only [unit43, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit23 : (z 23 = true) := by
    simpa only [unit42, unit41, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c161
  have unit20 : (z 20 = true) := by
    simpa only [unit23, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit56, unit20, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit54 : ¬ (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit54, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  have unit69 : (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c601
  have unit22 : ¬ (z 22 = true) := by
    simpa only [neg0, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit19 : ¬ (z 19 = true) := by
    simpa only [neg0, unit20, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit22, unit23, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit36, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566
  have unit52 : (z 52 = true) := by
    simpa only [unit71, unit54, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c569
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit25, unit26, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit45 : (z 45 = true) := by
    simpa only [unit62, unit43, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c263
  have unit51 : (z 51 = true) := by
    simpa only [unit34, unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c536
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit68 : (z 68 = true) := by
    simpa only [unit75, unit70, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509
  have unit47 : (z 47 = true) := by
    simpa only [unit28, unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c333
  have unit65 : (z 65 = true) := by
    simpa only [neg3, neg1, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c339
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit65, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c370
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit74, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c479
  simpa only [neg4, unit48, unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410

private theorem derive683 (z : ℕ → Bool)
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c264 : (z 26 = true) ∨ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 45 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true))
    : ¬ (z 46 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 44 = true) ∨ (z 43 = true) ∨ (z 63 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit27 : ¬ (z 27 = true) := by
    simpa only [neg4, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit45 : (z 45 = true) := by
    simpa only [neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  have unit26 : (z 26 = true) := by
    simpa only [neg3, neg2, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c264
  have unit25 : (z 25 = true) := by
    simpa only [neg1, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  simpa only [unit27, unit26, neg2, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c260

private theorem derive684 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true))
    (c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c679 : (z 44 = true) ∨ (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c601 : (z 54 = true) ∨ (z 53 = true) ∨ (z 37 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c682 : (z 21 = true) ∨ (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c683 : ¬ (z 46 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 44 = true) ∨ (z 43 = true) ∨ (z 63 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c511 : (z 51 = true) ∨ (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 68 = true))
    (c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c571 : (z 35 = true) ∨ (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c565 : (z 34 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 36 = true))
    : (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit61 : (z 61 = true) := by
    simpa only [neg1, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg1, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit39 : (z 39 = true) := by
    simpa only [unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg0, unit74, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c276
  have unit43 : ¬ (z 43 = true) := by
    simpa only [unit73, neg1, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c237
  have unit64 : (z 64 = true) := by
    simpa only [neg0, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit44 : (z 44 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c679
  have unit42 : ¬ (z 42 = true) := by
    simpa only [unit43, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit23 : (z 23 = true) := by
    simpa only [unit42, unit41, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c161
  have unit20 : (z 20 = true) := by
    simpa only [unit23, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit56, unit20, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit54 : ¬ (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit54, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c601
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  have unit69 : (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit21 : (z 21 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c682
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit38, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit24 : (z 24 = true) := by
    simpa only [unit23, unit41, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit24, unit44, unit43, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c683
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, neg0, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit68 : (z 68 = true) := by
    simpa only [unit67, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit51 : (z 51 = true) := by
    simpa only [unit70, unit69, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c511
  have unit52 : (z 52 = true) := by
    simpa only [unit51, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c534
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit70, unit51, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit35 : (z 35 = true) := by
    simpa only [unit54, unit53, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c571
  have unit36 : (z 36 = true) := by
    simpa only [unit35, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  simpa only [unit34, unit35, unit53, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c565

private theorem derive685 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c684 : (z 63 = true) ∨ (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true))
    (c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c302 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 44 = true))
    (c308 : (z 75 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c52 : (z 20 = true) ∨ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 39 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c371 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c602 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c397 : (z 48 = true) ∨ (z 47 = true) ∨ (z 49 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c535 : (z 70 = true) ∨ (z 51 = true) ∨ (z 53 = true) ∨ ¬ (z 34 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg1, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit61 : (z 61 = true) := by
    simpa only [neg0, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit39 : (z 39 = true) := by
    simpa only [unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96
  have unit40 : (z 40 = true) := by
    simpa only [unit59, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit41 : (z 41 = true) := by
    simpa only [unit40, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit63 : (z 63 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c684
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270
  have unit43 : (z 43 = true) := by
    simpa only [neg0, unit61, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c238
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c194
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg0, unit41, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c198
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit22 : (z 22 = true) := by
    simpa only [unit23, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit23, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit63, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c302
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit75, unit45, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c308
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg1, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit64, unit28, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit37 : (z 37 = true) := by
    simpa only [unit20, unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c52
  have unit54 : ¬ (z 54 = true) := by
    simpa only [unit55, unit19, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c371
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit54, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit53 : ¬ (z 53 = true) := by
    simpa only [unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c602
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit49 : (z 49 = true) := by
    simpa only [unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c397
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit73, unit49, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c444
  have unit51 : (z 51 = true) := by
    simpa only [unit70, unit53, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c535
  simpa only [unit75, unit68, unit70, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509

private theorem derive686 (z : ℕ → Bool)
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    : ¬ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg6, neg0, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit42 : (z 42 = true) := by
    simpa only [neg4, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c194
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit62, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270
  simpa only [unit61, neg3, unit42, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232

private theorem derive687 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c205 : (z 42 = true) ∨ (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 59 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c97 : (z 39 = true) ∨ (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 56 = true))
    : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg2, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c205
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit56 : (z 56 = true) := by
    simpa only [unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  simpa only [neg1, unit58, unit57, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c97

private theorem derive688 (z : ℕ → Bool)
    (c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    : (z 42 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg1, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c161
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit40, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit61 : (z 61 = true) := by
    simpa only [unit39, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg3, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg5, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit57 : (z 57 = true) := by
    simpa only [unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  simpa only [unit39, unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96

private theorem derive689 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c688 : (z 42 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c160 : (z 23 = true) ∨ (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 42 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c686 : ¬ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c262 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c295 : (z 45 = true) ∨ (z 44 = true) ∨ (z 46 = true))
    (c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true))
    (c331 : (z 64 = true) ∨ (z 45 = true) ∨ (z 47 = true) ∨ ¬ (z 28 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c371 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c367 : (z 29 = true) ∨ (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 46 = true))
    (c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c52 : (z 20 = true) ∨ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 39 = true))
    (c401 : (z 30 = true) ∨ (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 47 = true))
    (c407 : (z 78 = true) ∨ (z 65 = true) ∨ (z 67 = true) ∨ ¬ (z 48 = true))
    (c23 : (z 73 = true) ∨ (z 72 = true) ∨ (z 56 = true) ∨ ¬ (z 37 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c614 : (z 78 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    : ¬ (z 63 = true) ∨ ¬ (z 22 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit60 : (z 60 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit42 : (z 42 = true) := by
    simpa only [neg2, neg3, unit60, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c688
  have unit40 : (z 40 = true) := by
    simpa only [neg2, neg3, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c160
  have unit21 : ¬ (z 21 = true) := by
    simpa only [neg2, neg1, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit25 : (z 25 = true) := by
    simpa only [unit24, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg5, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit43, neg0, unit25, neg3, unit60, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c686
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit62, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c262
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg5, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c295
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit45, unit62, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c306
  have unit47 : (z 47 = true) := by
    simpa only [unit64, unit45, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c331
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit77, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg4, unit40, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg4, unit46, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit27, unit28, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c327
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit58, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c371
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit48 : (z 48 = true) := by
    simpa only [unit29, unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c367
  have unit38 : (z 38 = true) := by
    simpa only [unit21, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c88
  have unit37 : (z 37 = true) := by
    simpa only [unit20, unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c52
  have unit49 : (z 49 = true) := by
    simpa only [unit30, unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c401
  have unit67 : (z 67 = true) := by
    simpa only [neg5, unit65, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c407
  have unit72 : (z 72 = true) := by
    simpa only [unit73, unit56, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c23
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit73, unit49, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c444
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg5, unit54, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c614
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  simpa only [unit70, unit69, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541

private theorem derive690 (z : ℕ → Bool)
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c688 : (z 42 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c160 : (z 23 = true) ∨ (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 42 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c689 : ¬ (z 63 = true) ∨ ¬ (z 22 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c49 : (z 38 = true) ∨ (z 37 = true) ∨ (z 39 = true))
    (c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true))
    (c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c15 : (z 55 = true) ∨ (z 54 = true) ∨ (z 38 = true) ∨ ¬ (z 19 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c367 : (z 29 = true) ∨ (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 46 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c389 : (z 30 = true) ∨ (z 29 = true) ∨ (z 31 = true))
    (c401 : (z 30 = true) ∨ (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 47 = true))
    (c429 : (z 30 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 32 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c581 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 72 = true))
    (c436 : (z 67 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true))
    (c458 : (z 32 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 33 = true))
    (c539 : (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 53 = true))
    (c502 : (z 33 = true) ∨ (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 52 = true))
    : ¬ (z 22 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit60 : (z 60 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit42 : (z 42 = true) := by
    simpa only [neg1, neg2, unit60, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c688
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit40 : (z 40 = true) := by
    simpa only [neg1, neg2, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c160
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit25 : (z 25 = true) := by
    simpa only [unit24, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit21 : ¬ (z 21 = true) := by
    simpa only [neg1, neg0, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c689
  have unit64 : (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit61 : (z 61 = true) := by
    simpa only [unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg4, unit42, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c206
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit75, unit56, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c49
  have unit65 : (z 65 = true) := by
    simpa only [neg3, unit63, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c339
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit27, unit28, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c327
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit64, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit54 : (z 54 = true) := by
    simpa only [unit55, unit38, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c15
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit48 : (z 48 = true) := by
    simpa only [unit29, unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c367
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : (z 71 = true) := by
    simpa only [neg4, unit55, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit31 : (z 31 = true) := by
    simpa only [unit30, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c389
  have unit49 : (z 49 = true) := by
    simpa only [unit30, unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c401
  have unit32 : ¬ (z 32 = true) := by
    simpa only [unit30, unit31, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c429
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg4, unit48, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit77, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c581
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit67, unit31, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c436
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit32, unit31, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c458
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit70, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c539
  simpa only [unit33, unit50, unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c502

private theorem derive691 (z : ℕ → Bool)
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    : ¬ (z 61 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 42 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit60 : (z 60 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [neg0, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg4, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c206
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  simpa only [unit75, unit56, unit58, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95

private theorem derive692 (z : ℕ → Bool)
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c688 : (z 42 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c160 : (z 23 = true) ∨ (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 42 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c690 : ¬ (z 22 = true) ∨ (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c124 : (z 22 = true) ∨ (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c305 : (z 75 = true) ∨ (z 62 = true) ∨ (z 64 = true) ∨ ¬ (z 45 = true))
    (c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true))
    (c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true))
    (c355 : (z 29 = true) ∨ (z 28 = true) ∨ (z 30 = true))
    (c691 : ¬ (z 61 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 42 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c302 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 44 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true))
    (c603 : (z 72 = true) ∨ (z 53 = true) ∨ (z 37 = true) ∨ ¬ (z 36 = true))
    (c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true))
    : (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit60 : (z 60 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit42 : (z 42 = true) := by
    simpa only [neg0, neg1, unit60, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c688
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit40 : (z 40 = true) := by
    simpa only [neg0, neg1, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c160
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit22 : ¬ (z 22 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c690
  have unit21 : (z 21 = true) := by
    simpa only [unit22, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit39 : (z 39 = true) := by
    simpa only [unit22, unit40, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c124
  have unit24 : (z 24 = true) := by
    simpa only [neg0, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit25 : ¬ (z 25 = true) := by
    simpa only [neg0, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit44 : (z 44 = true) := by
    simpa only [unit25, unit43, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c231
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit64 : (z 64 = true) := by
    simpa only [unit75, unit62, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c305
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit26, unit27, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c293
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c322
  have unit30 : (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c355
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit39, unit42, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c691
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg3, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit63 : (z 63 = true) := by
    simpa only [unit62, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit77, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg2, unit40, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit63, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c302
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit57, unit21, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg2, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit64, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c336
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit38, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit37, unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c13
  have unit53 : (z 53 = true) := by
    simpa only [unit72, unit37, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c603
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit66, unit30, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c402
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit49, unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit52 : (z 52 = true) := by
    simpa only [unit35, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  simpa only [neg2, unit69, unit71, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c543

private theorem derive693 (z : ℕ → Bool)
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c163 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 42 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c692 : (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c601 : (z 54 = true) ∨ (z 53 = true) ∨ (z 37 = true))
    (c635 : (z 54 = true) ∨ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ (z 71 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true))
    (c539 : (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 53 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c512 : (z 75 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c338 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c365 : (z 65 = true) ∨ (z 46 = true) ∨ (z 48 = true) ∨ ¬ (z 29 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c407 : (z 78 = true) ∨ (z 65 = true) ∨ (z 67 = true) ∨ ¬ (z 48 = true))
    : (z 22 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit59 : (z 59 = true) := by
    simpa only [neg5, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit40 : (z 40 = true) := by
    simpa only [neg3, unit59, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c163
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg4, unit40, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit60 : (z 60 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit77, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit55 : (z 55 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit58, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit23 : (z 23 = true) := by
    simpa only [neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c692
  have unit20 : (z 20 = true) := by
    simpa only [unit23, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit56, unit20, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit37, unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg5, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit43 : (z 43 = true) := by
    simpa only [neg2, unit60, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit63 : (z 63 = true) := by
    simpa only [unit62, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit21 : ¬ (z 21 = true) := by
    simpa only [neg0, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit24 : ¬ (z 24 = true) := by
    simpa only [neg0, unit23, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit38 : (z 38 = true) := by
    simpa only [unit21, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c88
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit54 : ¬ (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit44 : (z 44 = true) := by
    simpa only [unit25, unit43, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c231
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c601
  have unit52 : (z 52 = true) := by
    simpa only [unit54, unit39, unit37, unit40, unit57, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c635
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit25, unit26, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit62, unit26, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  have unit69 : (z 69 = true) := by
    simpa only [neg4, unit71, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c543
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit70, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c539
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit45, unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c306
  have unit29 : (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit75, unit51, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c512
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c338
  have unit48 : (z 48 = true) := by
    simpa only [unit65, unit46, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c365
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  simpa only [neg5, unit65, unit67, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c407

private theorem derive694 (z : ℕ → Bool)
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c641 : ¬ (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 39 = true) ∨ (z 37 = true) ∨ ¬ (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 41 = true) ∨ (z 71 = true))
    : ¬ (z 52 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 24 = true) ∨ (z 71 = true) ∨ (z 37 = true) ∨ ¬ (z 39 = true) ∨ (z 57 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit53 : (z 53 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  simpa only [neg8, neg2, unit53, neg0, neg5, neg4, neg7, neg6, neg9, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c641

private theorem derive695 (z : ℕ → Bool)
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c692 : (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c163 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 42 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c693 : (z 22 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    (c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true))
    (c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c295 : (z 45 = true) ∨ (z 44 = true) ∨ (z 46 = true))
    (c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c371 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c694 : ¬ (z 52 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 24 = true) ∨ (z 71 = true) ∨ (z 37 = true) ∨ ¬ (z 39 = true) ∨ (z 57 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c408 : (z 48 = true) ∨ (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 67 = true))
    (c368 : (z 65 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c332 : (z 28 = true) ∨ (z 45 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 47 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c328 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 27 = true))
    : (z 61 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit60 : (z 60 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg4, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit43 : (z 43 = true) := by
    simpa only [neg1, unit60, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit23 : (z 23 = true) := by
    simpa only [neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c692
  have unit55 : (z 55 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg4, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit63 : (z 63 = true) := by
    simpa only [unit62, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit77, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit40 : (z 40 = true) := by
    simpa only [neg2, unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c163
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg3, unit40, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit58, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit20 : (z 20 = true) := by
    simpa only [unit23, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit56, unit20, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit37, unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit22 : (z 22 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c693
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit40, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit24 : (z 24 = true) := by
    simpa only [unit23, neg2, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit57, unit21, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit25 : (z 25 = true) := by
    simpa only [unit24, neg1, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit43, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c226
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c13
  have unit44 : ¬ (z 44 = true) := by
    simpa only [neg0, unit25, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit62, unit26, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit46 : (z 46 = true) := by
    simpa only [unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c295
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit45, unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c306
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg3, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit66 : (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c371
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit54, unit24, unit71, unit37, unit39, unit57, unit40, unit23, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c694
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit48 : (z 48 = true) := by
    simpa only [unit65, unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c408
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit65, unit46, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c368
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  have unit28 : (z 28 = true) := by
    simpa only [unit45, unit46, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c332
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  simpa only [unit29, unit28, unit46, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c328

private theorem derive696 (z : ℕ → Bool)
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    (c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true))
    (c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c329 : (z 46 = true) ∨ (z 45 = true) ∨ (z 47 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c654 : ¬ (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c53 : (z 20 = true) ∨ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    : ¬ (z 22 = true) ∨ ¬ (z 38 = true) ∨ (z 39 = true) ∨ ¬ (z 44 = true) ∨ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 55 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11⟩
  have unit64 : (z 64 = true) := by
    simpa only [neg4, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit24 : (z 24 = true) := by
    simpa only [neg10, neg11, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit25 : (z 25 = true) := by
    simpa only [unit24, neg9, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192
  have unit26 : (z 26 = true) := by
    simpa only [unit25, neg8, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c226
  have unit27 : (z 27 = true) := by
    simpa only [unit26, neg3, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c260
  have unit45 : ¬ (z 45 = true) := by
    simpa only [neg7, unit26, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit46 : ¬ (z 46 = true) := by
    simpa only [neg4, unit27, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c329
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, neg4, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit66, unit47, unit46, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c654
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit49, unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c442
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit70 : (z 70 = true) := by
    simpa only [unit69, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit71 : (z 71 = true) := by
    simpa only [unit70, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  have unit54 : (z 54 = true) := by
    simpa only [neg6, neg5, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit19 : ¬ (z 19 = true) := by
    simpa only [neg6, unit54, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit37 : (z 37 = true) := by
    simpa only [unit54, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit20 : (z 20 = true) := by
    simpa only [neg2, neg1, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c53
  have unit21 : (z 21 = true) := by
    simpa only [unit20, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  simpa only [unit19, unit20, neg1, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47

private theorem derive697 (z : ℕ → Bool)
    (c692 : (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c695 : (z 61 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c691 : ¬ (z 61 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 42 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c85 : (z 39 = true) ∨ (z 38 = true) ∨ (z 40 = true))
    (c696 : ¬ (z 22 = true) ∨ ¬ (z 38 = true) ∨ (z 39 = true) ∨ ¬ (z 44 = true) ∨ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 55 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c51 : (z 56 = true) ∨ (z 37 = true) ∨ (z 39 = true) ∨ ¬ (z 20 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c536 : (z 34 = true) ∨ (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 53 = true))
    (c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c581 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 72 = true))
    (c491 : (z 33 = true) ∨ (z 32 = true) ∨ (z 34 = true))
    (c502 : (z 33 = true) ∨ (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 52 = true))
    (c512 : (z 75 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true))
    (c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c432 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true))
    (c365 : (z 65 = true) ∨ (z 46 = true) ∨ (z 48 = true) ∨ ¬ (z 29 = true))
    : ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit23 : (z 23 = true) := by
    simpa only [neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c692
  have unit60 : (z 60 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit43 : (z 43 = true) := by
    simpa only [neg0, unit60, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit73, unit43, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit61 : (z 61 = true) := by
    simpa only [neg0, neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c695
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit62, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c270
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg3, neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c206
  have unit39 : ¬ (z 39 = true) := by
    simpa only [unit61, neg0, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c691
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit64 : (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c303
  have unit40 : ¬ (z 40 = true) := by
    simpa only [unit59, unit23, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c85
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit38, unit39, unit44, unit63, unit72, unit55, unit62, unit43, neg0, unit23, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c696
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit22, unit23, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit20 : (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit21, unit20, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit37 : (z 37 = true) := by
    simpa only [unit56, unit39, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c51
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit53 : (z 53 = true) := by
    simpa only [unit36, unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c604
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit36, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit25, unit26, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit62, unit26, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit71 : (z 71 = true) := by
    simpa only [neg3, unit55, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  have unit51 : (z 51 = true) := by
    simpa only [unit34, unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c536
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c288
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit77, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c581
  have unit32 : (z 32 = true) := by
    simpa only [unit33, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c491
  have unit50 : (z 50 = true) := by
    simpa only [unit33, unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c502
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit75, unit51, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c512
  have unit29 : (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit46, unit63, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c340
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit68, unit32, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c470
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit49, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c432
  simpa only [unit65, unit46, unit48, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c365

private theorem derive698 (z : ℕ → Bool)
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c159 : (z 59 = true) ∨ (z 40 = true) ∨ (z 42 = true) ∨ ¬ (z 23 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    : (z 40 = true) ∨ (z 42 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit39 : ¬ (z 39 = true) := by
    simpa only [neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c159
  have unit61 : (z 61 = true) := by
    simpa only [unit39, neg1, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit58 : (z 58 = true) := by
    simpa only [unit59, neg6, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit57 : (z 57 = true) := by
    simpa only [neg0, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  simpa only [unit39, unit56, unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96

private theorem derive699 (z : ℕ → Bool)
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c692 : (z 23 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c697 : ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true))
    (c227 : (z 43 = true) ∨ (z 42 = true) ∨ (z 44 = true))
    (c698 : (z 40 = true) ∨ (z 42 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c131 : (z 76 = true) ∨ (z 57 = true) ∨ (z 59 = true) ∨ ¬ (z 40 = true))
    (c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c236 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c26 : (z 73 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    (c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true))
    (c263 : (z 62 = true) ∨ (z 43 = true) ∨ (z 45 = true) ∨ ¬ (z 26 = true))
    (c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c305 : (z 75 = true) ∨ (z 62 = true) ∨ (z 64 = true) ∨ ¬ (z 45 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c491 : (z 33 = true) ∨ (z 32 = true) ∨ (z 34 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c467 : (z 68 = true) ∨ (z 49 = true) ∨ (z 51 = true) ∨ ¬ (z 32 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c441 : (z 73 = true) ∨ (z 66 = true) ∨ (z 68 = true) ∨ ¬ (z 49 = true))
    : ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit60 : (z 60 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit77 : (z 77 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg1, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit23 : (z 23 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c692
  have unit42 : ¬ (z 42 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c697
  have unit43 : ¬ (z 43 = true) := by
    simpa only [unit42, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c194
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c227
  have unit40 : (z 40 = true) := by
    simpa only [unit42, unit23, neg0, unit60, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c698
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit42, neg0, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit57 : (z 57 = true) := by
    simpa only [neg1, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c131
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c166
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit42, unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c236
  have unit39 : (z 39 = true) := by
    simpa only [unit61, unit42, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit63 : (z 63 = true) := by
    simpa only [unit62, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit56 : (z 56 = true) := by
    simpa only [unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit58, unit39, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit20 : (z 20 = true) := by
    simpa only [unit23, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit22, unit23, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit73, unit37, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c26
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit21, unit20, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit53 : (z 53 = true) := by
    simpa only [unit36, unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c604
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit36, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit25, unit26, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c259
  have unit45 : (z 45 = true) := by
    simpa only [unit62, unit43, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c263
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit71, unit35, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c572
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  have unit64 : (z 64 = true) := by
    simpa only [unit75, unit62, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c305
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, unit71, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c534
  have unit32 : (z 32 = true) := by
    simpa only [unit33, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c491
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg1, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c508
  have unit49 : (z 49 = true) := by
    simpa only [unit68, unit51, unit32, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c467
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  simpa only [unit73, unit66, unit68, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c441

private theorem derive700 (z : ℕ → Bool)
    (c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c466 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true))
    (c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true))
    : ¬ (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 51 = true) ∨ (z 52 = true) ∨ ¬ (z 35 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit32 : ¬ (z 32 = true) := by
    simpa only [neg1, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c470
  have unit50 : (z 50 = true) := by
    simpa only [neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c466
  have unit33 : (z 33 = true) := by
    simpa only [neg3, neg2, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c503
  have unit34 : (z 34 = true) := by
    simpa only [unit33, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  simpa only [unit32, unit33, neg2, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c497

private theorem derive701 (z : ℕ → Bool)
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c599 : (z 35 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 19 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true))
    (c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true))
    (c512 : (z 75 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    (c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true))
    (c700 : ¬ (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 51 = true) ∨ (z 52 = true) ∨ ¬ (z 35 = true))
    (c443 : (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 66 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c371 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true))
    (c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true))
    (c262 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c230 : (z 25 = true) ∨ (z 42 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 44 = true))
    (c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    : ¬ (z 23 = true) ∨ (z 71 = true) ∨ ¬ (z 54 = true) ∨ (z 72 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ (z 62 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 43 = true) ∨ (z 42 = true) ∨ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13⟩
  have unit70 : (z 70 = true) := by
    simpa only [neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit20 : (z 20 = true) := by
    simpa only [neg0, neg8, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit21 : (z 21 = true) := by
    simpa only [neg7, neg10, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit19 : (z 19 = true) := by
    simpa only [unit20, neg5, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  have unit36 : (z 36 = true) := by
    simpa only [unit19, neg4, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit35 : (z 35 = true) := by
    simpa only [unit36, neg2, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c599
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg3, unit36, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit52 : ¬ (z 52 = true) := by
    simpa only [neg1, unit35, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c572
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c533
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit52, neg1, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c545
  have unit68 : ¬ (z 68 = true) := by
    simpa only [neg13, unit51, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c512
  have unit67 : (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c473
  have unit49 : ¬ (z 49 = true) := by
    simpa only [unit68, unit51, unit52, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c700
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit49, unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c443
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit64 : (z 64 = true) := by
    simpa only [unit65, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c371
  have unit45 : (z 45 = true) := by
    simpa only [neg9, neg6, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c306
  have unit44 : (z 44 = true) := by
    simpa only [neg11, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c262
  have unit26 : ¬ (z 26 = true) := by
    simpa only [neg9, neg11, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit25 : (z 25 = true) := by
    simpa only [neg12, neg11, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c230
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit26, unit25, neg11, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c226
  simpa only [unit24, neg0, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186

private theorem derive702 (z : ℕ → Bool)
    (c193 : (z 42 = true) ∨ (z 41 = true) ∨ (z 43 = true))
    (c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c125 : (z 22 = true) ∨ (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c131 : (z 76 = true) ∨ (z 57 = true) ∨ (z 59 = true) ∨ ¬ (z 40 = true))
    (c63 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 57 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c26 : (z 73 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true))
    (c701 : ¬ (z 23 = true) ∨ (z 71 = true) ∨ ¬ (z 54 = true) ∨ (z 72 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ (z 62 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 43 = true) ∨ (z 42 = true) ∨ (z 75 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c229 : (z 61 = true) ∨ (z 42 = true) ∨ (z 44 = true) ∨ ¬ (z 25 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c305 : (z 75 = true) ∨ (z 62 = true) ∨ (z 64 = true) ∨ ¬ (z 45 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true))
    (c539 : (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 53 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c512 : (z 75 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true))
    : ¬ (z 39 = true) ∨ (z 42 = true) ∨ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 77 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit43 : (z 43 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c193
  have unit62 : ¬ (z 62 = true) := by
    simpa only [neg4, unit43, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c240
  have unit40 : (z 40 = true) := by
    simpa only [neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg6, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg2, unit40, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit22 : (z 22 = true) := by
    simpa only [neg2, unit40, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c125
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, neg5, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit56 : (z 56 = true) := by
    simpa only [unit75, unit58, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg1, unit59, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit57 : (z 57 = true) := by
    simpa only [neg6, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c131
  have unit55 : (z 55 = true) := by
    simpa only [unit56, unit74, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c63
  have unit63 : (z 63 = true) := by
    simpa only [unit62, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit38 : (z 38 = true) := by
    simpa only [neg0, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit72 : ¬ (z 72 = true) := by
    simpa only [neg4, unit37, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c26
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c610
  have unit70 : (z 70 = true) := by
    simpa only [unit71, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c575
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit71, unit54, unit72, unit37, unit38, unit63, unit22, neg0, unit62, unit40, unit43, neg1, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c701
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit23, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit44 : (z 44 = true) := by
    simpa only [unit61, neg1, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c229
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit64 : (z 64 = true) := by
    simpa only [unit75, unit62, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c305
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit53 : (z 53 = true) := by
    simpa only [unit36, unit54, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c604
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit65 : ¬ (z 65 = true) := by
    simpa only [neg6, unit46, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c342
  have unit52 : (z 52 = true) := by
    simpa only [unit35, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit65, unit64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c372
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit69 : (z 69 = true) := by
    simpa only [neg6, unit71, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c543
  have unit51 : (z 51 = true) := by
    simpa only [unit52, unit70, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c539
  have unit68 : (z 68 = true) := by
    simpa only [unit67, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  simpa only [unit75, unit51, unit68, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c512

private theorem derive703 (z : ℕ → Bool)
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c702 : ¬ (z 39 = true) ∨ (z 42 = true) ∨ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 77 = true) ∨ (z 76 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    : (z 42 = true) ∨ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 77 = true) ∨ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg5, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit74 : (z 74 = true) := by
    simpa only [unit75, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit40 : (z 40 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit39 : ¬ (z 39 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c702
  have unit61 : (z 61 = true) := by
    simpa only [unit39, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit72 : (z 72 = true) := by
    simpa only [unit61, unit74, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg2, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg5, unit40, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c134
  simpa only [unit56, unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57

private theorem derive704 (z : ℕ → Bool)
    (c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c685 : (z 60 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c699 : ¬ (z 41 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c703 : (z 42 = true) ∨ (z 41 = true) ∨ ¬ (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 77 = true) ∨ (z 76 = true))
    (c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    (c691 : ¬ (z 61 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 42 = true) ∨ (z 76 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c98 : (z 75 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    : (z 76 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c173
  have unit75 : ¬ (z 75 = true) := by
    simpa only [neg0, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c138
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg1, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit60 : (z 60 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c685
  have unit41 : ¬ (z 41 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c699
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit60, unit73, unit77, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c703
  have unit40 : ¬ (z 40 = true) := by
    simpa only [unit41, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c158
  have unit39 : (z 39 = true) := by
    simpa only [unit40, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit39, unit42, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c691
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : (z 59 = true) := by
    simpa only [neg1, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit58 : (z 58 = true) := by
    simpa only [unit59, unit77, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit57 : (z 57 = true) := by
    simpa only [unit40, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit75, unit39, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c98
  simpa only [unit56, unit55, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58

private theorem derive705 (z : ℕ → Bool)
    (c135 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 59 = true))
    (c98 : (z 75 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 39 = true) ∨ (z 75 = true) ∨ ¬ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit57 : (z 57 = true) := by
    simpa only [neg0, neg5, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c135
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg4, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c98
  simpa only [unit56, neg2, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c58

private theorem derive706 (z : ℕ → Bool)
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c511 : (z 51 = true) ∨ (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 68 = true))
    (c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c505 : (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 52 = true))
    (c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c478 : (z 74 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c471 : (z 49 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 51 = true))
    (c498 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 32 = true))
    (c458 : (z 32 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 33 = true))
    (c440 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true))
    (c423 : (z 31 = true) ∨ (z 30 = true) ∨ (z 32 = true))
    (c434 : (z 31 = true) ∨ (z 48 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 50 = true))
    (c396 : (z 31 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 29 = true))
    (c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c375 : (z 47 = true) ∨ (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 64 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c338 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c297 : (z 63 = true) ∨ (z 44 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ (z 61 = true) ∨ (z 74 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit69 : (z 69 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit51 : (z 51 = true) := by
    simpa only [neg1, unit69, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c511
  have unit52 : (z 52 = true) := by
    simpa only [unit51, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c534
  have unit34 : ¬ (z 34 = true) := by
    simpa only [neg1, unit51, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit50 : (z 50 = true) := by
    simpa only [unit51, unit69, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c505
  have unit35 : ¬ (z 35 = true) := by
    simpa only [neg2, unit52, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c572
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg6, unit50, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c478
  have unit49 : (z 49 = true) := by
    simpa only [unit50, neg0, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c471
  have unit32 : ¬ (z 32 = true) := by
    simpa only [unit34, unit33, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c498
  have unit31 : ¬ (z 31 = true) := by
    simpa only [unit32, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c458
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit67, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c440
  have unit65 : (z 65 = true) := by
    simpa only [unit66, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c405
  have unit30 : (z 30 = true) := by
    simpa only [unit31, unit32, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c423
  have unit48 : (z 48 = true) := by
    simpa only [unit31, unit49, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c434
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit31, unit30, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c396
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit66, unit30, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c402
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit29, unit30, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit47, unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c375
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit47, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  have unit27 : (z 27 = true) := by
    simpa only [unit28, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit64, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c338
  have unit44 : (z 44 = true) := by
    simpa only [unit63, unit46, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c297
  simpa only [neg6, neg5, unit63, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271

private theorem derive707 (z : ℕ → Bool)
    (c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c536 : (z 34 = true) ∨ (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 53 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    : ¬ (z 52 = true) ∨ (z 51 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 37 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit35 : ¬ (z 35 = true) := by
    simpa only [neg2, neg0, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c572
  have unit34 : (z 34 = true) := by
    simpa only [neg1, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c536
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit35, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit19 : (z 19 = true) := by
    simpa only [unit36, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit20 : (z 20 = true) := by
    simpa only [unit19, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  simpa only [unit36, unit19, neg6, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11

private theorem derive708 (z : ℕ → Bool)
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c409 : (z 48 = true) ∨ (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 65 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c404 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 47 = true))
    (c436 : (z 67 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true))
    (c469 : (z 32 = true) ∨ (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 49 = true))
    (c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true))
    (c492 : (z 33 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 34 = true))
    : (z 63 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 66 = true) ∨ (z 51 = true) ∨ (z 67 = true) ∨ ¬ (z 62 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit64 : ¬ (z 64 = true) := by
    simpa only [neg0, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit48 : (z 48 = true) := by
    simpa only [neg5, neg3, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c409
  have unit47 : (z 47 = true) := by
    simpa only [unit64, unit65, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit49 : (z 49 = true) := by
    simpa only [unit48, neg3, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c404
  have unit31 : ¬ (z 31 = true) := by
    simpa only [neg5, unit48, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c436
  have unit32 : (z 32 = true) := by
    simpa only [neg4, neg2, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c469
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit31, unit32, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c463
  simpa only [unit33, unit32, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c492

private theorem derive709 (z : ℕ → Bool)
    (c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c708 : (z 63 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 66 = true) ∨ (z 51 = true) ∨ (z 67 = true) ∨ ¬ (z 62 = true))
    (c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true))
    (c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true))
    (c196 : (z 24 = true) ∨ (z 41 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 43 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    : ¬ (z 34 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 66 = true) ∨ (z 51 = true) ∨ (z 67 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 62 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true) ∨ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg12, neg11, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c158
  have unit39 : (z 39 = true) := by
    simpa only [unit40, neg12, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121
  have unit36 : (z 36 = true) := by
    simpa only [neg2, neg6, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566
  have unit19 : (z 19 = true) := by
    simpa only [unit36, neg7, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit20 : (z 20 = true) := by
    simpa only [unit19, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit22 : (z 22 = true) := by
    simpa only [neg8, unit39, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit63 : (z 63 = true) := by
    simpa only [neg0, neg1, neg3, neg4, neg5, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c708
  have unit44 : (z 44 = true) := by
    simpa only [neg10, neg9, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c272
  have unit43 : (z 43 = true) := by
    simpa only [neg11, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c228
  have unit25 : ¬ (z 25 = true) := by
    simpa only [neg10, neg11, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c232
  have unit24 : (z 24 = true) := by
    simpa only [neg12, neg11, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c196
  have unit23 : (z 23 = true) := by
    simpa only [unit22, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  simpa only [unit25, unit24, neg11, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192

private theorem derive710 (z : ℕ → Bool)
    (c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c705 : ¬ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 39 = true) ∨ (z 75 = true) ∨ ¬ (z 76 = true))
    (c168 : (z 41 = true) ∨ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c27 : (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 56 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c89 : (z 21 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c614 : (z 78 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c706 : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ (z 61 = true) ∨ (z 74 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    (c439 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c707 : ¬ (z 52 = true) ∨ (z 51 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 37 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c499 : (z 51 = true) ∨ (z 50 = true) ∨ (z 52 = true))
    (c709 : ¬ (z 34 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 66 = true) ∨ (z 51 = true) ∨ (z 67 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 62 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true) ∨ (z 41 = true))
    (c565 : (z 34 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 36 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    : ¬ (z 55 = true) ∨ ¬ (z 42 = true) ∨ (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c158
  have unit39 : (z 39 = true) := by
    simpa only [unit40, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121
  have unit73 : (z 73 = true) := by
    simpa only [neg6, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit76 : (z 76 = true) := by
    simpa only [neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit59 : (z 59 = true) := by
    simpa only [neg6, unit61, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit59, neg0, unit39, neg4, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c705
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg2, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c168
  have unit56 : (z 56 = true) := by
    simpa only [neg4, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit72 : (z 72 = true) := by
    simpa only [neg0, unit73, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c27
  have unit38 : (z 38 = true) := by
    simpa only [unit57, unit56, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit21 : (z 21 = true) := by
    simpa only [unit40, unit39, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c89
  have unit54 : (z 54 = true) := by
    simpa only [unit37, neg0, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg6, unit54, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c614
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg5, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit69 : (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit70, unit71, unit53, unit54, unit61, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c706
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit51 : ¬ (z 51 = true) := by
    simpa only [neg4, unit68, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509
  have unit66 : (z 66 = true) := by
    simpa only [unit67, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c439
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit51, unit71, unit53, unit54, unit21, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c707
  have unit35 : (z 35 = true) := by
    simpa only [unit52, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit50 : (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c499
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit50, unit35, unit66, unit51, unit67, unit53, unit54, unit21, unit62, unit61, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c709
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit34, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c565
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit36, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit19, unit38, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c47
  simpa only [unit19, unit36, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5

private theorem derive711 (z : ℕ → Bool)
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true))
    : (z 56 = true) ∨ (z 59 = true) ∨ (z 55 = true) ∨ ¬ (z 39 = true) ∨ (z 40 = true) ∨ (z 75 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit57 : (z 57 = true) := by
    simpa only [neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  have unit58 : (z 58 = true) := by
    simpa only [neg5, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  simpa only [neg4, neg1, unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c133

private theorem derive712 (z : ℕ → Bool)
    (c711 : (z 56 = true) ∨ (z 59 = true) ∨ (z 55 = true) ∨ ¬ (z 39 = true) ∨ (z 40 = true) ∨ (z 75 = true))
    (c98 : (z 75 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c92 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 38 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    : (z 59 = true) ∨ (z 55 = true) ∨ (z 75 = true) ∨ ¬ (z 39 = true) ∨ (z 40 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit56 : (z 56 = true) := by
    simpa only [neg0, neg1, neg3, neg4, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c711
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg2, neg3, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c98
  have unit57 : (z 57 = true) := by
    simpa only [unit58, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg4, neg3, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c92
  simpa only [unit38, neg1, unit56, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60

private theorem derive713 (z : ℕ → Bool)
    (c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true))
    (c710 : ¬ (z 55 = true) ∨ ¬ (z 42 = true) ∨ (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c712 : (z 59 = true) ∨ (z 55 = true) ∨ (z 75 = true) ∨ ¬ (z 39 = true) ∨ (z 40 = true))
    : ¬ (z 42 = true) ∨ (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c158
  have unit39 : (z 39 = true) := by
    simpa only [unit40, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c121
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c710
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg5, neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c206
  simpa only [unit59, unit55, neg3, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c712

private theorem derive714 (z : ℕ → Bool)
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true))
    : (z 59 = true) ∨ (z 58 = true) ∨ ¬ (z 61 = true) ∨ (z 42 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg3, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  simpa only [neg0, neg1, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c165

private theorem derive715 (z : ℕ → Bool)
    (c714 : (z 59 = true) ∨ (z 58 = true) ∨ ¬ (z 61 = true) ∨ (z 42 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c168 : (z 41 = true) ∨ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true))
    : (z 58 = true) ∨ ¬ (z 61 = true) ∨ (z 42 = true) ∨ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit59 : (z 59 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c714
  have unit60 : (z 60 = true) := by
    simpa only [unit59, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  simpa only [neg3, neg0, unit59, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c168

private theorem derive716 (z : ℕ → Bool)
    (c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true))
    (c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 57 = true) ∨ (z 38 = true) ∨ (z 39 = true) ∨ ¬ (z 58 = true) ∨ (z 55 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit56 : (z 56 = true) := by
    simpa only [neg2, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c96
  simpa only [neg1, neg4, unit56, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c60

private theorem derive717 (z : ℕ → Bool)
    (c716 : ¬ (z 57 = true) ∨ (z 38 = true) ∨ (z 39 = true) ∨ ¬ (z 58 = true) ∨ (z 55 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    : (z 38 = true) ∨ (z 55 = true) ∨ (z 39 = true) ∨ ¬ (z 58 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg0, neg2, neg3, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c716
  have unit56 : (z 56 = true) := by
    simpa only [neg1, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  simpa only [unit57, unit56, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94

private theorem derive718 (z : ℕ → Bool)
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c715 : (z 58 = true) ∨ ¬ (z 61 = true) ∨ (z 42 = true) ∨ (z 41 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c717 : (z 38 = true) ∨ (z 55 = true) ∨ (z 39 = true) ∨ ¬ (z 58 = true))
    : (z 55 = true) ∨ (z 42 = true) ∨ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit40 : (z 40 = true) := by
    simpa only [neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit61 : (z 61 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit58 : (z 58 = true) := by
    simpa only [unit61, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c715
  have unit39 : ¬ (z 39 = true) := by
    simpa only [neg2, unit40, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  simpa only [unit38, neg0, unit39, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c717

private theorem derive719 (z : ℕ → Bool)
    (c718 : (z 55 = true) ∨ (z 42 = true) ∨ (z 41 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    : (z 39 = true) ∨ (z 42 = true) ∨ (z 41 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c718
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit40 : (z 40 = true) := by
    simpa only [neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg0, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit61, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg2, unit60, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit56 : (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  simpa only [unit38, unit57, unit56, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61

private theorem derive720 (z : ℕ → Bool)
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    : (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 40 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg0, neg2, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  simpa only [neg0, unit57, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61

private theorem derive721 (z : ℕ → Bool)
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c713 : ¬ (z 42 = true) ∨ (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c193 : (z 42 = true) ∨ (z 41 = true) ∨ (z 43 = true))
    (c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true))
    (c718 : (z 55 = true) ∨ (z 42 = true) ∨ (z 41 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c719 : (z 39 = true) ∨ (z 42 = true) ∨ (z 41 = true))
    (c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true))
    (c125 : (z 22 = true) ∨ (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c27 : (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 56 = true))
    (c720 : (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 40 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c614 : (z 78 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c205 : (z 42 = true) ∨ (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 59 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c706 : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ (z 61 = true) ∨ (z 74 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c229 : (z 61 = true) ∨ (z 42 = true) ∨ (z 44 = true) ∨ ¬ (z 25 = true))
    (c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c532 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 33 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c308 : (z 75 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c492 : (z 33 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 34 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c457 : (z 32 = true) ∨ (z 31 = true) ∨ (z 33 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c433 : (z 67 = true) ∨ (z 48 = true) ∨ (z 50 = true) ∨ ¬ (z 31 = true))
    : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit73 : (z 73 = true) := by
    simpa only [neg4, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit42 : ¬ (z 42 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c713
  have unit43 : (z 43 = true) := by
    simpa only [unit42, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c193
  have unit40 : (z 40 = true) := by
    simpa only [neg0, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c157
  have unit55 : (z 55 = true) := by
    simpa only [unit42, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c718
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit39 : (z 39 = true) := by
    simpa only [unit42, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c719
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg0, unit40, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c128
  have unit22 : (z 22 = true) := by
    simpa only [neg0, unit40, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c125
  have unit56 : (z 56 = true) := by
    simpa only [neg2, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit72 : (z 72 = true) := by
    simpa only [unit55, unit73, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c27
  have unit38 : (z 38 = true) := by
    simpa only [unit56, unit39, unit55, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c720
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg1, unit38, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c62
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit59 : (z 59 = true) := by
    simpa only [unit58, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit21, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c119
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg4, unit54, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c614
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit42, unit61, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c205
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg3, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit69 : (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit70, unit71, unit53, unit54, unit61, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c706
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit51 : ¬ (z 51 = true) := by
    simpa only [neg2, unit68, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit44 : (z 44 = true) := by
    simpa only [unit61, unit42, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c229
  have unit52 : (z 52 = true) := by
    simpa only [unit35, unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c570
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit45 : (z 45 = true) := by
    simpa only [unit26, unit44, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c265
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit35, unit34, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c532
  have unit46 : (z 46 = true) := by
    simpa only [unit27, unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit64 : ¬ (z 64 = true) := by
    simpa only [neg2, unit45, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c308
  have unit32 : ¬ (z 32 = true) := by
    simpa only [unit33, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c492
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit64, unit28, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit31 : (z 31 = true) := by
    simpa only [unit32, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c457
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  simpa only [unit67, unit48, unit50, unit31, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c433

private theorem derive722 (z : ℕ → Bool)
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c236 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true))
    (c27 : (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 56 = true))
    (c720 : (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 40 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c614 : (z 78 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true))
    (c205 : (z 42 = true) ∨ (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 59 = true))
    (c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c706 : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 71 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) ∨ (z 61 = true) ∨ (z 74 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    (c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true))
    (c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true))
    (c491 : (z 33 = true) ∨ (z 32 = true) ∨ (z 34 = true))
    (c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c329 : (z 46 = true) ∨ (z 45 = true) ∨ (z 47 = true))
    (c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true))
    (c467 : (z 68 = true) ∨ (z 49 = true) ∨ (z 51 = true) ∨ ¬ (z 32 = true))
    (c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true))
    (c338 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c407 : (z 78 = true) ∨ (z 65 = true) ∨ (z 67 = true) ∨ ¬ (z 48 = true))
    : (z 58 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit41 : (z 41 = true) := by
    simpa only [neg3, neg4, neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit40 : (z 40 = true) := by
    simpa only [neg1, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit73 : (z 73 = true) := by
    simpa only [neg6, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit60 : (z 60 = true) := by
    simpa only [neg5, neg0, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit22 : ¬ (z 22 = true) := by
    simpa only [neg0, neg1, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit56 : (z 56 = true) := by
    simpa only [neg4, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit62 : ¬ (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c236
  have unit72 : (z 72 = true) := by
    simpa only [neg2, unit73, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c27
  have unit38 : (z 38 = true) := by
    simpa only [unit56, neg1, neg2, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c720
  have unit63 : (z 63 = true) := by
    simpa only [unit62, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg3, unit38, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c62
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit54 : (z 54 = true) := by
    simpa only [unit37, neg2, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit59 : (z 59 = true) := by
    simpa only [neg0, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit20 : (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit23 : (z 23 = true) := by
    simpa only [unit22, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit21, unit20, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg6, unit54, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c614
  have unit42 : (z 42 = true) := by
    simpa only [unit61, unit60, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c205
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit22, unit23, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c155
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg5, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit69 : (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit68 : ¬ (z 68 = true) := by
    simpa only [unit70, unit71, unit53, unit54, unit61, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c706
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c186
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit36, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit51 : ¬ (z 51 = true) := by
    simpa only [neg4, unit68, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509
  have unit44 : (z 44 = true) := by
    simpa only [unit25, unit43, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c231
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c219
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  have unit45 : ¬ (z 45 = true) := by
    simpa only [unit62, unit26, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c266
  have unit32 : (z 32 = true) := by
    simpa only [unit33, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c491
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit45, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c296
  have unit47 : (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c329
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit45, unit62, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c306
  have unit49 : (z 49 = true) := by
    simpa only [unit68, unit51, unit32, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c467
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c398
  have unit65 : ¬ (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c338
  simpa only [neg6, unit65, unit67, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c407

private theorem derive723 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c722 : (z 58 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c705 : ¬ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 39 = true) ∨ (z 75 = true) ∨ ¬ (z 76 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    : ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit41 : (z 41 = true) := by
    simpa only [neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit76 : (z 76 = true) := by
    simpa only [neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit58 : (z 58 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c722
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg4, unit41, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c170
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, neg1, neg0, neg3, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c705
  simpa only [unit60, unit59, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201

private theorem derive724 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 58 = true) ∨ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg5, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c170
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg1, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c127
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit38 : (z 38 = true) := by
    simpa only [unit40, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651
  have unit57 : (z 57 = true) := by
    simpa only [unit40, neg0, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  simpa only [neg4, unit38, neg2, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c62

private theorem derive725 (z : ℕ → Bool)
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c723 : ¬ (z 39 = true) ∨ ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c724 : ¬ (z 58 = true) ∨ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c687 : (z 61 = true) ∨ (z 39 = true) ∨ (z 42 = true) ∨ ¬ (z 60 = true))
    (c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true))
    (c163 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 42 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true))
    (c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true))
    : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit41 : (z 41 = true) := by
    simpa only [neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit39 : ¬ (z 39 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c723
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit39, neg0, unit41, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c724
  have unit60 : (z 60 = true) := by
    simpa only [neg3, unit58, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit42 : (z 42 = true) := by
    simpa only [unit61, unit39, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c687
  have unit59 : (z 59 = true) := by
    simpa only [neg4, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c203
  have unit40 : (z 40 = true) := by
    simpa only [unit41, unit59, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c163
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit38 : ¬ (z 38 = true) := by
    simpa only [unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit56 : (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c93
  simpa only [unit38, unit57, unit56, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c61

private theorem derive726 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c59 : (z 74 = true) ∨ (z 55 = true) ∨ (z 57 = true) ∨ ¬ (z 38 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit42 : ¬ (z 42 = true) := by
    simpa only [neg5, neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c206
  have unit57 : ¬ (z 57 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c130
  have unit40 : ¬ (z 40 = true) := by
    simpa only [unit42, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit38 : ¬ (z 38 = true) := by
    simpa only [neg4, neg2, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c59
  simpa only [unit40, neg3, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651

private theorem derive727 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c651 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ (z 38 = true))
    (c49 : (z 38 = true) ∨ (z 37 = true) ∨ (z 39 = true))
    (c124 : (z 22 = true) ∨ (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true))
    (c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true))
    (c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true))
    (c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true))
    (c15 : (z 55 = true) ∨ (z 54 = true) ∨ (z 38 = true) ∨ ¬ (z 19 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true))
    (c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true))
    (c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c397 : (z 48 = true) ∨ (z 47 = true) ∨ (z 49 = true))
    (c389 : (z 30 = true) ∨ (z 29 = true) ∨ (z 31 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c472 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 49 = true))
    (c433 : (z 67 = true) ∨ (z 48 = true) ∨ (z 50 = true) ∨ ¬ (z 31 = true))
    : (z 38 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ (z 59 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit44 : (z 44 = true) := by
    simpa only [neg5, unit61, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit40 : (z 40 = true) := by
    simpa only [neg10, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c651
  have unit37 : (z 37 = true) := by
    simpa only [neg0, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c49
  have unit22 : (z 22 = true) := by
    simpa only [neg8, unit40, neg10, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c124
  have unit23 : ¬ (z 23 = true) := by
    simpa only [neg7, unit40, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit23, unit22, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c120
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c185
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit21, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c78
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit24, unit25, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c225
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c254
  have unit54 : (z 54 = true) := by
    simpa only [neg9, neg0, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c15
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit46 : (z 46 = true) := by
    simpa only [unit27, neg4, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c299
  have unit28 : (z 28 = true) := by
    simpa only [unit27, unit26, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c287
  have unit53 : (z 53 = true) := by
    simpa only [unit54, neg3, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit71 : (z 71 = true) := by
    simpa only [neg12, neg9, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit47 : ¬ (z 47 = true) := by
    simpa only [neg2, unit28, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit29 : ¬ (z 29 = true) := by
    simpa only [unit27, unit28, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c327
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg11, unit53, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit47, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c364
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit29, unit28, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c356
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit70, unit34, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit66, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c406
  have unit49 : (z 49 = true) := by
    simpa only [unit48, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c397
  have unit31 : (z 31 = true) := by
    simpa only [unit30, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c389
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit68, unit49, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c472
  simpa only [unit67, unit48, unit50, unit31, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c433

private theorem derive728 (z : ℕ → Bool)
    (c511 : (z 51 = true) ∨ (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 68 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c578 : (z 53 = true) ∨ (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 72 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c53 : (z 20 = true) ∨ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true))
    (c536 : (z 34 = true) ∨ (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 53 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true))
    : (z 51 = true) ∨ ¬ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 72 = true) ∨ (z 39 = true) ∨ (z 55 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit69 : ¬ (z 69 = true) := by
    simpa only [neg0, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c511
  have unit71 : (z 71 = true) := by
    simpa only [neg2, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit54 : (z 54 = true) := by
    simpa only [neg6, neg4, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit53 : (z 53 = true) := by
    simpa only [neg2, unit71, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c578
  have unit19 : ¬ (z 19 = true) := by
    simpa only [neg6, unit54, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit37 : (z 37 = true) := by
    simpa only [unit54, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit20 : (z 20 = true) := by
    simpa only [neg5, neg3, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c53
  have unit34 : (z 34 = true) := by
    simpa only [neg0, unit52, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c536
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  simpa only [unit36, unit35, unit53, unit34, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c566

private theorem derive729 (z : ℕ → Bool)
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c97 : (z 39 = true) ∨ (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 56 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c727 : (z 38 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ (z 59 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c728 : (z 51 = true) ∨ ¬ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 72 = true) ∨ (z 39 = true) ∨ (z 55 = true))
    (c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c160 : (z 23 = true) ∨ (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 42 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c578 : (z 53 = true) ∨ (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 72 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true))
    (c601 : (z 54 = true) ∨ (z 53 = true) ∨ (z 37 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c567 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    (c505 : (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 52 = true))
    (c53 : (z 20 = true) ∨ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true))
    (c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true))
    (c478 : (z 74 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true))
    (c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true))
    (c440 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c531 : (z 33 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 35 = true))
    (c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true))
    (c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true))
    (c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true))
    (c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true))
    (c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c436 : (z 67 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true))
    (c363 : (z 47 = true) ∨ (z 46 = true) ∨ (z 48 = true))
    : ¬ (z 34 = true) ∨ ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9⟩
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg3, neg5, neg6, neg7, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit57 : (z 57 = true) := by
    simpa only [neg3, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg4, neg3, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c97
  have unit72 : (z 72 = true) := by
    simpa only [neg5, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit60 : (z 60 = true) := by
    simpa only [neg8, neg3, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit61 : (z 61 = true) := by
    simpa only [neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit73 : (z 73 = true) := by
    simpa only [neg9, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg7, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit38 : (z 38 = true) := by
    simpa only [unit65, unit64, unit72, unit45, unit43, unit42, unit59, neg4, neg5, neg6, neg8, neg9, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c727
  have unit51 : (z 51 = true) := by
    simpa only [neg1, neg2, unit38, unit72, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c728
  have unit40 : ¬ (z 40 = true) := by
    simpa only [neg4, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c86
  have unit23 : (z 23 = true) := by
    simpa only [unit40, neg6, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c160
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg2, neg0, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit71 : ¬ (z 71 = true) := by
    simpa only [unit53, neg2, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c578
  have unit54 : ¬ (z 54 = true) := by
    simpa only [neg9, unit71, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit69 : (z 69 = true) := by
    simpa only [neg2, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c541
  have unit37 : (z 37 = true) := by
    simpa only [unit54, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c601
  have unit19 : (z 19 = true) := by
    simpa only [unit54, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c567
  have unit50 : (z 50 = true) := by
    simpa only [unit51, unit69, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c505
  have unit20 : (z 20 = true) := by
    simpa only [neg4, unit38, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c53
  have unit21 : (z 21 = true) := by
    simpa only [unit20, unit38, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c48
  have unit67 : ¬ (z 67 = true) := by
    simpa only [neg7, unit50, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c478
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit37, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c11
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c114
  have unit66 : ¬ (z 66 = true) := by
    simpa only [unit67, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c440
  have unit35 : (z 35 = true) := by
    simpa only [neg0, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit24 : (z 24 = true) := by
    simpa only [unit23, neg6, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c156
  have unit47 : ¬ (z 47 = true) := by
    simpa only [neg8, unit64, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit33 : (z 33 = true) := by
    simpa only [neg0, unit52, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c531
  have unit25 : (z 25 = true) := by
    simpa only [unit24, unit42, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c192
  have unit26 : (z 26 = true) := by
    simpa only [unit25, unit43, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c226
  have unit32 : (z 32 = true) := by
    simpa only [unit33, unit51, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c497
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit44, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c260
  have unit31 : (z 31 = true) := by
    simpa only [unit32, unit50, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c463
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit63, unit27, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit48 : ¬ (z 48 = true) := by
    simpa only [unit67, unit31, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c436
  simpa only [unit47, unit46, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c363

private theorem derive730 (z : ℕ → Bool)
    (c537 : (z 34 = true) ∨ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 51 = true))
    (c567 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true))
    : (z 53 = true) ∨ (z 54 = true) ∨ (z 34 = true) ∨ ¬ (z 51 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit52 : ¬ (z 52 = true) := by
    simpa only [neg2, neg0, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c537
  simpa only [neg0, unit52, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c567

private theorem derive731 (z : ℕ → Bool)
    (c730 : (z 53 = true) ∨ (z 54 = true) ∨ (z 34 = true) ∨ ¬ (z 51 = true))
    (c602 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c51 : (z 56 = true) ∨ (z 37 = true) ∨ (z 39 = true) ∨ ¬ (z 20 = true))
    (c571 : (z 35 = true) ∨ (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true))
    (c565 : (z 34 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 36 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    : (z 54 = true) ∨ (z 34 = true) ∨ ¬ (z 51 = true) ∨ (z 56 = true) ∨ (z 39 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit53 : (z 53 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c730
  have unit37 : ¬ (z 37 = true) := by
    simpa only [neg0, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c602
  have unit52 : (z 52 = true) := by
    simpa only [neg2, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c534
  have unit20 : ¬ (z 20 = true) := by
    simpa only [neg3, unit37, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c51
  have unit35 : (z 35 = true) := by
    simpa only [neg0, unit53, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c571
  have unit36 : ¬ (z 36 = true) := by
    simpa only [neg1, unit35, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c565
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit36, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  simpa only [unit19, unit36, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5

private theorem derive732 (z : ℕ → Bool)
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c97 : (z 39 = true) ∨ (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 56 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c727 : (z 38 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ (z 59 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c728 : (z 51 = true) ∨ ¬ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 72 = true) ∨ (z 39 = true) ∨ (z 55 = true))
    (c729 : ¬ (z 34 = true) ∨ ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c731 : (z 54 = true) ∨ (z 34 = true) ∨ ¬ (z 51 = true) ∨ (z 56 = true) ∨ (z 39 = true))
    (c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c53 : (z 20 = true) ∨ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true))
    (c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true))
    (c502 : (z 33 = true) ∨ (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 52 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    (c471 : (z 49 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 51 = true))
    (c437 : (z 48 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 50 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8⟩
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg2, neg4, neg5, neg6, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit60 : (z 60 = true) := by
    simpa only [neg7, neg2, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit61 : (z 61 = true) := by
    simpa only [neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit73 : (z 73 = true) := by
    simpa only [neg8, neg7, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit57 : (z 57 = true) := by
    simpa only [neg2, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg3, neg2, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c97
  have unit72 : (z 72 = true) := by
    simpa only [neg4, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg6, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit38 : (z 38 = true) := by
    simpa only [unit65, unit64, unit72, unit45, unit43, unit42, unit59, neg3, neg4, neg5, neg7, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c727
  have unit51 : (z 51 = true) := by
    simpa only [neg0, neg1, unit38, unit72, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c728
  have unit34 : ¬ (z 34 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c729
  have unit54 : (z 54 = true) := by
    simpa only [unit34, unit51, unit56, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c731
  have unit19 : ¬ (z 19 = true) := by
    simpa only [neg4, unit54, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c18
  have unit37 : (z 37 = true) := by
    simpa only [unit54, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14
  have unit71 : (z 71 = true) := by
    simpa only [neg8, neg4, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit20 : (z 20 = true) := by
    simpa only [neg3, unit38, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c53
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit69 : ¬ (z 69 = true) := by
    simpa only [neg1, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c6
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit35 : (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c593
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c526
  have unit50 : (z 50 = true) := by
    simpa only [unit33, unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c502
  have unit67 : (z 67 = true) := by
    simpa only [neg6, unit69, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475
  have unit49 : (z 49 = true) := by
    simpa only [unit50, neg0, unit51, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c471
  have unit48 : (z 48 = true) := by
    simpa only [unit49, unit67, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c437
  simpa only [neg8, unit48, unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410

private theorem derive733 (z : ℕ → Bool)
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c732 : ¬ (z 68 = true) ∨ (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true))
    (c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true))
    (c439 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true))
    (c409 : (z 48 = true) ∨ (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 65 = true))
    (c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true))
    (c369 : (z 46 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 48 = true))
    (c404 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 47 = true))
    (c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true))
    (c361 : (z 28 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 30 = true))
    (c390 : (z 30 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 31 = true))
    (c423 : (z 31 = true) ∨ (z 30 = true) ∨ (z 32 = true))
    (c435 : (z 31 = true) ∨ (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 48 = true))
    (c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c708 : (z 63 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 66 = true) ∨ (z 51 = true) ∨ (z 67 = true) ∨ ¬ (z 62 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c569 : (z 71 = true) ∨ (z 52 = true) ∨ (z 54 = true) ∨ ¬ (z 35 = true))
    : (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg3, neg4, neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit41 : (z 41 = true) := by
    simpa only [neg3, neg4, neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit60 : (z 60 = true) := by
    simpa only [neg5, neg1, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg1, unit55, unit41, neg3, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg3, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit73 : (z 73 = true) := by
    simpa only [neg6, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit68 : ¬ (z 68 = true) := by
    simpa only [neg0, neg1, neg2, unit55, unit41, neg3, neg5, neg6, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c732
  have unit51 : ¬ (z 51 = true) := by
    simpa only [neg4, unit68, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c509
  have unit69 : (z 69 = true) := by
    simpa only [unit68, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit71 : ¬ (z 71 = true) := by
    simpa only [neg0, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit68, unit69, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c474
  have unit54 : ¬ (z 54 = true) := by
    simpa only [neg6, unit71, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c611
  have unit66 : (z 66 = true) := by
    simpa only [unit67, unit68, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c439
  have unit48 : (z 48 = true) := by
    simpa only [unit67, unit66, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c409
  have unit47 : (z 47 = true) := by
    simpa only [unit64, unit65, unit66, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c374
  have unit46 : (z 46 = true) := by
    simpa only [unit47, unit65, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c369
  have unit49 : (z 49 = true) := by
    simpa only [unit48, unit66, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c404
  have unit28 : ¬ (z 28 = true) := by
    simpa only [unit64, unit45, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c334
  have unit27 : ¬ (z 27 = true) := by
    simpa only [unit63, unit44, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit29 : (z 29 = true) := by
    simpa only [unit28, unit27, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c321
  have unit30 : ¬ (z 30 = true) := by
    simpa only [unit28, unit29, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c361
  have unit31 : ¬ (z 31 = true) := by
    simpa only [unit30, unit29, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c390
  have unit32 : (z 32 = true) := by
    simpa only [unit31, unit30, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c423
  have unit50 : (z 50 = true) := by
    simpa only [unit31, unit49, unit48, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c435
  have unit33 : ¬ (z 33 = true) := by
    simpa only [unit31, unit32, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c463
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit51, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit63, unit50, unit66, unit51, unit67, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c708
  have unit35 : (z 35 = true) := by
    simpa only [unit34, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  simpa only [unit71, unit52, unit54, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c569

private theorem derive734 (z : ℕ → Bool)
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c97 : (z 39 = true) ∨ (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 56 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c727 : (z 38 = true) ∨ ¬ (z 65 = true) ∨ (z 64 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) ∨ (z 59 = true) ∨ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c733 : (z 70 = true) ∨ (z 58 = true) ∨ (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true))
    : (z 58 = true) ∨ (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit41 : (z 41 = true) := by
    simpa only [neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit73 : (z 73 = true) := by
    simpa only [neg5, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit60 : (z 60 = true) := by
    simpa only [neg4, neg0, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit59 : ¬ (z 59 = true) := by
    simpa only [neg0, unit55, unit41, neg2, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit57 : (z 57 = true) := by
    simpa only [neg0, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg1, neg0, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c97
  have unit63 : ¬ (z 63 = true) := by
    simpa only [neg2, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit72 : (z 72 = true) := by
    simpa only [unit55, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c21
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit38 : (z 38 = true) := by
    simpa only [unit65, unit64, unit72, unit45, unit43, unit42, unit59, neg1, unit55, unit41, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c727
  have unit70 : (z 70 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, neg5, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c733
  have unit71 : (z 71 = true) := by
    simpa only [unit70, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c576
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg4, unit70, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit54 : (z 54 = true) := by
    simpa only [unit55, unit72, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c613
  have unit37 : ¬ (z 37 = true) := by
    simpa only [unit53, unit54, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  simpa only [unit37, unit54, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c14

private theorem derive735 (z : ℕ → Bool)
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c734 : (z 58 = true) ∨ (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c717 : (z 38 = true) ∨ (z 55 = true) ∨ (z 39 = true) ∨ ¬ (z 58 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c59 : (z 74 = true) ∨ (z 55 = true) ∨ (z 57 = true) ∨ ¬ (z 38 = true))
    (c136 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 57 = true))
    : (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit55 : ¬ (z 55 = true) := by
    simpa only [neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit41 : (z 41 = true) := by
    simpa only [neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit76 : (z 76 = true) := by
    simpa only [neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit58 : (z 58 = true) := by
    simpa only [neg0, neg1, neg2, neg3, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c734
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg3, unit41, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c170
  have unit38 : (z 38 = true) := by
    simpa only [unit55, neg0, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c717
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit57 : (z 57 = true) := by
    simpa only [neg1, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c59
  simpa only [unit59, unit58, unit76, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c136

private theorem derive736 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true))
    (c98 : (z 75 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true))
    (c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true))
    (c136 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 57 = true))
    : ¬ (z 58 = true) ∨ ¬ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 76 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit60 : ¬ (z 60 = true) := by
    simpa only [neg5, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c170
  have unit56 : ¬ (z 56 = true) := by
    simpa only [neg4, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c98
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c202
  have unit57 : (z 57 = true) := by
    simpa only [unit56, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c57
  simpa only [unit59, neg0, neg6, unit57, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c136

private theorem derive737 (z : ℕ → Bool)
    (c677 : ¬ (z 78 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 95 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c180 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 76 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c144 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 75 = true))
    (c35 : (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 74 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c735 : (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c736 : ¬ (z 58 = true) ∨ ¬ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 76 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c363 : (z 47 = true) ∨ (z 46 = true) ∨ (z 48 = true))
    (c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    : ¬ (z 91 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 95 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit78 : ¬ (z 78 = true) := by
    simpa only [neg0, neg2, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c677
  have unit76 : (z 76 = true) := by
    simpa only [unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit77 : ¬ (z 77 = true) := by
    simpa only [unit78, neg3, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c180
  have unit73 : (z 73 = true) := by
    simpa only [unit78, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit75 : ¬ (z 75 = true) := by
    simpa only [unit77, unit76, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c144
  have unit74 : ¬ (z 74 = true) := by
    simpa only [unit78, unit73, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c35
  have unit41 : (z 41 = true) := by
    simpa only [unit74, unit75, unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit74, unit75, unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit39 : (z 39 = true) := by
    simpa only [unit74, unit75, unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c735
  have unit40 : (z 40 = true) := by
    simpa only [unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit39, unit55, unit41, unit75, unit77, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c736
  have unit60 : (z 60 = true) := by
    simpa only [unit77, unit58, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit58, unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit56 : (z 56 = true) := by
    simpa only [unit75, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, unit55, unit41, unit74, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit55, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit71 : (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit74, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit24 : (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit53 : ¬ (z 53 = true) := by
    simpa only [unit72, unit36, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit53, unit72, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit63, unit27, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c330
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c363
  have unit50 : (z 50 = true) := by
    simpa only [unit69, unit52, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c501
  have unit67 : ¬ (z 67 = true) := by
    simpa only [unit78, unit48, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410
  simpa only [unit74, unit67, unit69, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475

private theorem derive738 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c245 : (z 91 = true) ∨ (z 78 = true) ∨ (z 74 = true) ∨ ¬ (z 61 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c32 : (z 55 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true))
    : (z 78 = true) ∨ (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit74 : (z 74 = true) := by
    simpa only [neg3, neg0, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c245
  have unit73 : (z 73 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  simpa only [neg2, neg0, unit73, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c32

private theorem derive739 (z : ℕ → Bool)
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c738 : (z 78 = true) ∨ (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true))
    (c248 : (z 91 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c670 : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true))
    : (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit61 : (z 61 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit78 : (z 78 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c738
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg2, unit61, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c248
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg0, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg0, unit78, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c215
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit72 : (z 72 = true) := by
    simpa only [unit73, neg0, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit72, unit75, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676
  simpa only [unit61, unit60, unit72, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c670

private theorem derive740 (z : ℕ → Bool)
    (c739 : (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c248 : (z 91 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c33 : (z 55 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 78 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c739
  have unit61 : (z 61 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg2, unit61, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c248
  have unit73 : (z 73 = true) := by
    simpa only [neg0, neg3, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  simpa only [neg1, unit74, unit73, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c33

private theorem derive741 (z : ℕ → Bool)
    (c739 : (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c740 : ¬ (z 78 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c180 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 76 = true))
    : (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg0, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c739
  have unit78 : ¬ (z 78 = true) := by
    simpa only [neg0, neg1, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c740
  have unit76 : (z 76 = true) := by
    simpa only [unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  simpa only [unit78, unit77, neg2, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c180

private theorem derive742 (z : ℕ → Bool)
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c180 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 76 = true))
    : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit76 : (z 76 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  simpa only [neg0, neg1, neg2, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c180

private theorem derive743 (z : ℕ → Bool)
    (c741 : (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c742 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true))
    (c34 : (z 91 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c247 : (z 61 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 77 = true) ∨ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg1, neg2, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c741
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit78 : (z 78 = true) := by
    simpa only [neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c742
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg1, unit55, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c34
  have unit73 : (z 73 = true) := by
    simpa only [unit78, neg3, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  simpa only [unit61, unit74, unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c247

private theorem derive744 (z : ℕ → Bool)
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c34 : (z 91 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true))
    (c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c675 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c674 : (z 60 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c615 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 55 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c671 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c673 : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c724 : ¬ (z 58 = true) ∨ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c640 : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c412 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 65 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c477 : (z 50 = true) ∨ (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 67 = true))
    : ¬ (z 78 = true) ∨ (z 77 = true) ∨ ¬ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3, neg4⟩
  have unit61 : ¬ (z 61 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg3, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c34
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg1, neg0, neg4, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c215
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c101
  have unit72 : (z 72 = true) := by
    simpa only [unit73, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit61, unit75, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c675
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit60, unit72, unit74, unit73, unit76, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c674
  have unit71 : (z 71 = true) := by
    simpa only [unit72, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c615
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c235
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, neg2, unit60, unit74, unit75, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c671
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit58 : (z 58 = true) := by
    simpa only [unit57, neg2, unit60, unit72, unit73, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c673
  have unit40 : (z 40 = true) := by
    simpa only [unit57, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit41 : (z 41 = true) := by
    simpa only [unit60, unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit39 : (z 39 = true) := by
    simpa only [unit58, neg2, unit41, unit74, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c724
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit37 : (z 37 = true) := by
    simpa only [unit56, neg2, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit38 : (z 38 = true) := by
    simpa only [unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit54 : (z 54 = true) := by
    simpa only [unit37, neg2, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit56, unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit20, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg1, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit76, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit43 : (z 43 = true) := by
    simpa only [unit24, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit47 : (z 47 = true) := by
    simpa only [unit43, unit44, unit64, unit42, unit41, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c640
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit66 : (z 66 = true) := by
    simpa only [neg1, unit64, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit70, unit34, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit67 : (z 67 = true) := by
    simpa only [unit66, neg0, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c412
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  simpa only [unit50, unit69, unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c477

private theorem derive745 (z : ℕ → Bool)
    (c741 : (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c743 : ¬ (z 77 = true) ∨ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c744 : ¬ (z 78 = true) ∨ (z 77 = true) ∨ ¬ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c31 : (z 91 = true) ∨ (z 78 = true) ∨ (z 74 = true) ∨ ¬ (z 55 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c246 : (z 61 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true))
    : (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c741
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit77 : ¬ (z 77 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c743
  have unit78 : ¬ (z 78 = true) := by
    simpa only [unit77, unit55, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c744
  have unit74 : (z 74 = true) := by
    simpa only [neg0, unit78, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c31
  have unit73 : (z 73 = true) := by
    simpa only [unit78, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  simpa only [unit61, unit78, unit73, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c246

private theorem derive746 (z : ℕ → Bool)
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c35 : (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 74 = true))
    (c66 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c735 : (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c139 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 58 = true))
    (c347 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 64 = true))
    (c551 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 70 = true))
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c577 : (z 77 = true) ∨ (z 70 = true) ∨ (z 72 = true) ∨ ¬ (z 53 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true))
    (c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c363 : (z 47 = true) ∨ (z 46 = true) ∨ (z 48 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    : (z 78 = true) ∨ (z 77 = true) ∨ (z 94 = true) ∨ ¬ (z 91 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit73 : (z 73 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg0, unit73, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c35
  have unit75 : ¬ (z 75 = true) := by
    simpa only [unit74, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c66
  have unit41 : (z 41 = true) := by
    simpa only [unit74, unit75, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit39 : (z 39 = true) := by
    simpa only [unit74, unit75, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c735
  have unit58 : ¬ (z 58 = true) := by
    simpa only [neg2, unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c139
  have unit64 : ¬ (z 64 = true) := by
    simpa only [neg2, unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c347
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg2, unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c551
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit74, unit75, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit40 : (z 40 = true) := by
    simpa only [unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit60 : (z 60 = true) := by
    simpa only [neg1, unit58, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit58, unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit56 : (z 56 = true) := by
    simpa only [unit75, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, unit55, unit41, unit74, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit55, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit71 : (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit53 : ¬ (z 53 = true) := by
    simpa only [neg1, unit70, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c577
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit74, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit24 : (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit63, unit27, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit50 : (z 50 = true) := by
    simpa only [unit69, unit52, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c501
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c330
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c363
  have unit67 : (z 67 = true) := by
    simpa only [unit74, unit69, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475
  simpa only [neg0, unit48, unit65, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410

private theorem derive747 (z : ℕ → Bool)
    (c745 : (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c737 : ¬ (z 91 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 95 = true))
    (c112 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c746 : (z 78 = true) ∨ (z 77 = true) ∨ (z 94 = true) ∨ ¬ (z 91 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true))
    (c345 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c103 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 57 = true))
    (c313 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 63 = true))
    (c517 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 69 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c670 : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c615 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 55 = true))
    (c673 : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c724 : ¬ (z 58 = true) ∨ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c640 : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c412 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 65 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c477 : (z 50 = true) ∨ (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 67 = true))
    : (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit91 : (z 91 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c745
  have unit94 : ¬ (z 94 = true) := by
    simpa only [unit91, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c737
  have unit93 : ¬ (z 93 = true) := by
    simpa only [unit94, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c112
  have unit78 : (z 78 = true) := by
    simpa only [neg0, unit94, unit91, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c746
  have unit76 : ¬ (z 76 = true) := by
    simpa only [neg0, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg0, unit78, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c215
  have unit75 : (z 75 = true) := by
    simpa only [unit76, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c345
  have unit74 : ¬ (z 74 = true) := by
    simpa only [unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit72 : (z 72 = true) := by
    simpa only [unit73, neg0, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit93, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c103
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit93, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c313
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit93, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c517
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit72, unit75, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit60, unit72, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c670
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit71 : (z 71 = true) := by
    simpa only [unit72, unit78, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c615
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit55, unit60, unit72, unit73, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c673
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit40 : (z 40 = true) := by
    simpa only [unit57, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit41 : (z 41 = true) := by
    simpa only [unit60, unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit39 : (z 39 = true) := by
    simpa only [unit58, unit55, unit41, unit74, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c724
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit37 : (z 37 = true) := by
    simpa only [unit56, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit38 : (z 38 = true) := by
    simpa only [unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit56, unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit20, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit70 : ¬ (z 70 = true) := by
    simpa only [neg0, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit43 : (z 43 = true) := by
    simpa only [unit24, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit47 : (z 47 = true) := by
    simpa only [unit43, unit44, unit64, unit42, unit41, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c640
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit66 : (z 66 = true) := by
    simpa only [neg0, unit64, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit70, unit34, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit78, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c412
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  simpa only [unit50, unit69, unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c477

private theorem derive748 (z : ℕ → Bool)
    (c737 : ¬ (z 91 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 95 = true))
    (c112 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true))
    (c75 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true))
    (c747 : (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c742 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true))
    (c179 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 78 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c36 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 78 = true))
    (c284 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 73 = true))
    (c630 : ¬ (z 74 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit94 : ¬ (z 94 = true) := by
    simpa only [neg0, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c737
  have unit93 : ¬ (z 93 = true) := by
    simpa only [unit94, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c112
  have unit92 : (z 92 = true) := by
    simpa only [unit93, unit94, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c75
  have unit77 : (z 77 = true) := by
    simpa only [neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c747
  have unit78 : (z 78 = true) := by
    simpa only [unit77, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c742
  have unit76 : (z 76 = true) := by
    simpa only [unit77, neg1, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c179
  have unit73 : (z 73 = true) := by
    simpa only [unit78, neg2, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  have unit74 : (z 74 = true) := by
    simpa only [unit73, neg0, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c36
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit92, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c284
  simpa only [unit74, unit77, unit78, unit75, unit73, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c630

private theorem derive749 (z : ℕ → Bool)
    (c745 : (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c748 : ¬ (z 91 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    : ¬ (z 95 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit91 : (z 91 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c745
  simpa only [unit91, neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c748

private theorem derive750 (z : ℕ → Bool)
    (c749 : ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c148 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c111 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c40 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c36 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 78 = true))
    (c284 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 73 = true))
    (c108 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 74 = true))
    (c630 : ¬ (z 74 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2, neg3⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa only [neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c749
  have unit94 : ¬ (z 94 = true) := by
    simpa only [unit95, neg3, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c148
  have unit93 : (z 93 = true) := by
    simpa only [unit94, unit95, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c111
  have unit92 : (z 92 = true) := by
    simpa only [neg2, unit93, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c40
  have unit73 : (z 73 = true) := by
    simpa only [neg0, neg3, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  have unit74 : (z 74 = true) := by
    simpa only [unit73, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c36
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit92, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c284
  have unit76 : (z 76 = true) := by
    simpa only [unit75, unit93, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c108
  simpa only [unit74, neg1, neg0, unit75, unit73, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c630

private theorem derive751 (z : ℕ → Bool)
    (c749 : ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c148 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c111 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true))
    (c40 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c750 : ¬ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c29 : (z 73 = true) ∨ (z 78 = true) ∨ (z 74 = true))
    (c71 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 75 = true))
    (c102 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    : ¬ (z 77 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa only [neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c749
  have unit94 : ¬ (z 94 = true) := by
    simpa only [unit95, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c148
  have unit93 : (z 93 = true) := by
    simpa only [unit94, unit95, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c111
  have unit92 : (z 92 = true) := by
    simpa only [neg1, unit93, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c40
  have unit78 : ¬ (z 78 = true) := by
    simpa only [neg0, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c750
  have unit76 : (z 76 = true) := by
    simpa only [unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit73 : ¬ (z 73 = true) := by
    simpa only [unit78, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit74 : (z 74 = true) := by
    simpa only [unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c29
  have unit75 : ¬ (z 75 = true) := by
    simpa only [unit73, unit74, unit92, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c71
  simpa only [unit75, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c102

private theorem derive752 (z : ℕ → Bool)
    (c749 : ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c148 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c751 : ¬ (z 77 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 96 = true))
    (c746 : (z 78 = true) ∨ (z 77 = true) ∨ (z 94 = true) ∨ ¬ (z 91 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    (c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true))
    (c345 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    (c674 : (z 60 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 72 = true) ∨ (z 74 = true) ∨ (z 73 = true) ∨ (z 76 = true) ∨ (z 77 = true))
    (c670 : ¬ (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true))
    (c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true))
    (c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true))
    (c615 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 55 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c671 : ¬ (z 57 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ (z 74 = true) ∨ ¬ (z 75 = true) ∨ (z 76 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c673 : (z 58 = true) ∨ (z 57 = true) ∨ ¬ (z 55 = true) ∨ (z 60 = true) ∨ ¬ (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true))
    (c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true))
    (c724 : ¬ (z 58 = true) ∨ (z 39 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 77 = true))
    (c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true))
    (c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true))
    (c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true))
    (c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true))
    (c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true))
    (c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true))
    (c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true))
    (c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true))
    (c681 : (z 20 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true))
    (c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true))
    (c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true))
    (c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true))
    (c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true))
    (c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true))
    (c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true))
    (c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true))
    (c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true))
    (c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true))
    (c640 : ¬ (z 43 = true) ∨ (z 47 = true) ∨ (z 44 = true) ∨ (z 64 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) ∨ (z 60 = true))
    (c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true))
    (c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true))
    (c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true))
    (c412 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 65 = true))
    (c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true))
    (c477 : (z 50 = true) ∨ (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 67 = true))
    : ¬ (z 91 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit95 : ¬ (z 95 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c749
  have unit94 : ¬ (z 94 = true) := by
    simpa only [unit95, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c148
  have unit77 : ¬ (z 77 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c751
  have unit78 : (z 78 = true) := by
    simpa only [unit77, unit94, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c746
  have unit76 : ¬ (z 76 = true) := by
    simpa only [unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174
  have unit73 : ¬ (z 73 = true) := by
    simpa only [unit77, unit78, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c215
  have unit75 : (z 75 = true) := by
    simpa only [unit76, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c345
  have unit74 : ¬ (z 74 = true) := by
    simpa only [unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit72 : (z 72 = true) := by
    simpa only [unit73, unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit72, unit75, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit60, unit72, unit74, unit73, unit76, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c674
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit60, unit72, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c670
  have unit55 : (z 55 = true) := by
    simpa only [unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit44 : ¬ (z 44 = true) := by
    simpa only [unit74, unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c271
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c269
  have unit59 : (z 59 = true) := by
    simpa only [unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c201
  have unit71 : (z 71 = true) := by
    simpa only [unit72, unit78, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c615
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit59, unit55, unit60, unit74, unit75, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c671
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit58 : (z 58 = true) := by
    simpa only [unit57, unit55, unit60, unit72, unit73, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c673
  have unit41 : (z 41 = true) := by
    simpa only [unit60, unit59, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c169
  have unit39 : (z 39 = true) := by
    simpa only [unit58, unit55, unit41, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c724
  have unit56 : ¬ (z 56 = true) := by
    simpa only [unit57, unit58, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c94
  have unit40 : (z 40 = true) := by
    simpa only [unit57, unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c132
  have unit37 : (z 37 = true) := by
    simpa only [unit56, unit55, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c25
  have unit42 : (z 42 = true) := by
    simpa only [unit41, unit59, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c164
  have unit38 : (z 38 = true) := by
    simpa only [unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c50
  have unit54 : (z 54 = true) := by
    simpa only [unit37, unit55, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c19
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit56, unit37, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c54
  have unit21 : ¬ (z 21 = true) := by
    simpa only [unit57, unit38, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c90
  have unit53 : (z 53 = true) := by
    simpa only [unit54, unit72, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c607
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit20, unit39, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c681
  have unit22 : (z 22 = true) := by
    simpa only [unit21, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c77
  have unit19 : (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c41
  have unit52 : (z 52 = true) := by
    simpa only [unit53, unit71, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c573
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit77, unit53, unit72, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c580
  have unit24 : ¬ (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c150
  have unit36 : ¬ (z 36 = true) := by
    simpa only [unit20, unit19, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c12
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit76, unit52, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c546
  have unit68 : (z 68 = true) := by
    simpa only [unit69, unit70, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c507
  have unit43 : (z 43 = true) := by
    simpa only [unit24, unit42, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c197
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit36, unit19, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c594
  have unit47 : (z 47 = true) := by
    simpa only [unit43, unit44, unit64, unit42, unit41, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c640
  have unit34 : (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c559
  have unit66 : (z 66 = true) := by
    simpa only [unit77, unit64, unit47, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c373
  have unit51 : ¬ (z 51 = true) := by
    simpa only [unit70, unit34, unit53, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c538
  have unit67 : (z 67 = true) := by
    simpa only [unit66, unit78, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c412
  have unit50 : ¬ (z 50 = true) := by
    simpa only [unit51, unit52, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c500
  simpa only [unit50, unit69, unit68, unit67, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c477

private theorem derive753 (z : ℕ → Bool)
    (c739 : (z 77 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c744 : ¬ (z 78 = true) ∨ (z 77 = true) ∨ ¬ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c31 : (z 91 = true) ∨ (z 78 = true) ∨ (z 74 = true) ∨ ¬ (z 55 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c246 : (z 61 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true))
    : (z 77 = true) ∨ ¬ (z 96 = true) ∨ (z 91 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg0, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c739
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit78 : ¬ (z 78 = true) := by
    simpa only [neg0, unit55, neg2, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c744
  have unit74 : (z 74 = true) := by
    simpa only [neg2, unit78, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c31
  have unit73 : (z 73 = true) := by
    simpa only [unit78, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  simpa only [unit61, unit78, unit73, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c246

private theorem derive754 (z : ℕ → Bool)
    (c752 : ¬ (z 91 = true) ∨ ¬ (z 96 = true))
    (c753 : (z 77 = true) ∨ ¬ (z 96 = true) ∨ (z 91 = true))
    (c749 : ¬ (z 95 = true) ∨ ¬ (z 96 = true))
    (c148 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c177 : (z 59 = true) ∨ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 76 = true))
    (c383 : (z 65 = true) ∨ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 76 = true))
    (c29 : (z 73 = true) ∨ (z 78 = true) ∨ (z 74 = true))
    (c102 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c350 : (z 94 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c142 : (z 94 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true))
    (c280 : (z 62 = true) ∨ (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true))
    (c338 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true))
    (c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true))
    (c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    : (z 78 = true) ∨ ¬ (z 96 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit91 : ¬ (z 91 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c752
  have unit77 : (z 77 = true) := by
    simpa only [neg1, unit91, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c753
  have unit95 : ¬ (z 95 = true) := by
    simpa only [neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c749
  have unit94 : ¬ (z 94 = true) := by
    simpa only [unit95, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c148
  have unit76 : (z 76 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg0, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit59 : (z 59 = true) := by
    simpa only [neg0, unit77, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c177
  have unit65 : (z 65 = true) := by
    simpa only [neg0, unit77, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c383
  have unit74 : (z 74 = true) := by
    simpa only [unit73, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c29
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c102
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit94, unit75, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c350
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit94, unit75, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c142
  have unit62 : (z 62 = true) := by
    simpa only [unit73, unit74, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c280
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit64, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c338
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit58, unit59, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c171
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit63, unit62, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c276
  simpa only [unit61, unit60, unit74, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678

private theorem derive755 (z : ℕ → Bool)
    (c753 : (z 77 = true) ∨ ¬ (z 96 = true) ∨ (z 91 = true))
    (c754 : (z 78 = true) ∨ ¬ (z 96 = true))
    (c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true))
    (c740 : ¬ (z 78 = true) ∨ (z 55 = true) ∨ (z 91 = true) ∨ ¬ (z 96 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    (c34 : (z 91 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c247 : (z 61 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 96 = true) ∨ (z 91 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit77 : (z 77 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c753
  have unit78 : (z 78 = true) := by
    simpa only [neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c754
  have unit73 : (z 73 = true) := by
    simpa only [unit78, neg0, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c216
  have unit55 : (z 55 = true) := by
    simpa only [unit78, neg1, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c740
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626
  have unit74 : ¬ (z 74 = true) := by
    simpa only [neg1, unit55, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c34
  simpa only [unit61, unit74, unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c247

private theorem derive756 (z : ℕ → Bool)
    (c752 : ¬ (z 91 = true) ∨ ¬ (z 96 = true))
    (c755 : ¬ (z 96 = true) ∨ (z 91 = true))
    : ¬ (z 96 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit91 : ¬ (z 91 = true) := by
    simpa only [negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c752
  simpa only [negated, unit91, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c755

private theorem derive757 (z : ℕ → Bool)
    (c33 : (z 55 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true))
    (c247 : (z 61 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    : ¬ (z 73 = true) ∨ (z 74 = true) ∨ ¬ (z 78 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg1, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c33
  have unit61 : (z 61 = true) := by
    simpa only [neg1, neg0, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c247
  simpa only [unit55, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626

private theorem derive758 (z : ℕ → Bool)
    (c757 : ¬ (z 73 = true) ∨ (z 74 = true) ∨ ¬ (z 78 = true))
    (c65 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true))
    (c213 : (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true))
    (c621 : (z 72 = true) ∨ (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    : (z 74 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit73 : ¬ (z 73 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c757
  have unit75 : (z 75 = true) := by
    simpa only [neg0, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c65
  have unit60 : (z 60 = true) := by
    simpa only [unit73, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c213
  have unit72 : (z 72 = true) := by
    simpa only [unit73, neg1, neg2, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c621
  simpa only [unit60, unit72, unit75, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676

private theorem derive759 (z : ℕ → Bool)
    (c756 : ¬ (z 96 = true))
    (c758 : (z 74 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true))
    (c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true))
    (c214 : (z 96 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c622 : (z 96 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c678 : (z 61 = true) ∨ (z 60 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    (c629 : ¬ (z 61 = true) ∨ (z 72 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 77 = true))
    : ¬ (z 78 = true) ∨ ¬ (z 77 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1⟩
  have unit96 : ¬ (z 96 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c756
  have unit74 : (z 74 = true) := by
    simpa only [neg0, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c758
  have unit73 : (z 73 = true) := by
    simpa only [neg0, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c30
  have unit60 : ¬ (z 60 = true) := by
    simpa only [unit96, neg1, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c214
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit96, neg1, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c622
  have unit61 : (z 61 = true) := by
    simpa only [unit60, unit74, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c678
  simpa only [unit61, unit72, unit74, neg1, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c629

private theorem derive760 (z : ℕ → Bool)
    (c756 : ¬ (z 96 = true))
    (c759 : ¬ (z 78 = true) ∨ ¬ (z 77 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true))
    (c742 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true))
    (c29 : (z 73 = true) ∨ (z 78 = true) ∨ (z 74 = true))
    (c183 : (z 96 = true) ∨ (z 95 = true) ∨ (z 91 = true))
    (c102 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c68 : (z 56 = true) ∨ (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true))
    (c71 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 75 = true))
    (c280 : (z 62 = true) ∨ (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true))
    (c40 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true))
    (c316 : (z 93 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c106 : (z 93 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true))
    (c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true))
    (c64 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 55 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    : ¬ (z 77 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit96 : ¬ (z 96 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c756
  have unit78 : ¬ (z 78 = true) := by
    simpa only [negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c759
  have unit76 : (z 76 = true) := by
    simpa only [unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit73 : ¬ (z 73 = true) := by
    simpa only [unit78, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c210
  have unit95 : ¬ (z 95 = true) := by
    simpa only [unit78, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c742
  have unit74 : (z 74 = true) := by
    simpa only [unit73, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c29
  have unit91 : (z 91 = true) := by
    simpa only [unit96, unit95, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c183
  have unit75 : (z 75 = true) := by
    simpa only [unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c102
  have unit56 : (z 56 = true) := by
    simpa only [unit73, unit74, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c68
  have unit92 : ¬ (z 92 = true) := by
    simpa only [unit73, unit74, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c71
  have unit62 : (z 62 = true) := by
    simpa only [unit73, unit74, unit75, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c280
  have unit93 : ¬ (z 93 = true) := by
    simpa only [unit92, unit91, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c40
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit93, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c316
  have unit57 : ¬ (z 57 = true) := by
    simpa only [unit93, unit74, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c106
  have unit61 : ¬ (z 61 = true) := by
    simpa only [unit63, unit62, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c276
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit57, unit56, unit74, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c64
  simpa only [unit55, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625

private theorem derive761 (z : ℕ → Bool)
    (c32 : (z 55 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true))
    (c246 : (z 61 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true))
    (c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true))
    : ¬ (z 74 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) := by
  by_contra negated
  simp only [not_or, not_not] at negated
  rcases negated with ⟨neg0, neg1, neg2⟩
  have unit55 : (z 55 = true) := by
    simpa only [neg1, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c32
  have unit61 : (z 61 = true) := by
    simpa only [neg1, neg2, neg0, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c246
  simpa only [unit55, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c626

private theorem derive762 (z : ℕ → Bool)
    (c760 : ¬ (z 77 = true))
    (c704 : (z 76 = true) ∨ (z 78 = true))
    (c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true))
    (c761 : ¬ (z 74 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true))
    (c66 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true))
    (c725 : ¬ (z 55 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c721 : (z 41 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c735 : (z 39 = true) ∨ (z 74 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ (z 78 = true))
    (c625 : (z 55 = true) ∨ (z 61 = true))
    (c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c736 : ¬ (z 58 = true) ∨ ¬ (z 39 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 76 = true))
    (c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true))
    (c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true))
    (c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true))
    (c726 : ¬ (z 59 = true) ∨ (z 58 = true) ∨ (z 55 = true) ∨ ¬ (z 41 = true) ∨ (z 74 = true) ∨ (z 78 = true))
    (c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true))
    (c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true))
    (c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true))
    (c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true))
    (c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true))
    (c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true))
    (c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true))
    (c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true))
    (c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true))
    (c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true))
    (c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true))
    (c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true))
    (c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true))
    (c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true))
    (c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true))
    (c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true))
    (c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true))
    (c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true))
    (c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true))
    (c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true))
    (c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true))
    (c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true))
    (c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true))
    (c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true))
    (c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true))
    (c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true))
    (c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true))
    (c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true))
    (c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true))
    (c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true))
    (c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true))
    (c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true))
    (c363 : (z 47 = true) ∨ (z 46 = true) ∨ (z 48 = true))
    (c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true))
    (c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true))
    (c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true))
    : (z 78 = true) := by
  by_contra negated
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  have unit76 : (z 76 = true) := by
    simpa only [negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c704
  have unit73 : (z 73 = true) := by
    simpa only [negated, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c209
  have unit74 : ¬ (z 74 = true) := by
    simpa only [negated, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c761
  have unit75 : ¬ (z 75 = true) := by
    simpa only [unit74, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c66
  have unit55 : ¬ (z 55 = true) := by
    simpa only [unit74, unit75, unit77, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c725
  have unit41 : (z 41 = true) := by
    simpa only [unit74, unit75, unit77, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c721
  have unit39 : (z 39 = true) := by
    simpa only [unit74, unit75, unit77, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c735
  have unit61 : (z 61 = true) := by
    simpa only [unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c625
  have unit40 : (z 40 = true) := by
    simpa only [unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c122
  have unit58 : ¬ (z 58 = true) := by
    simpa only [unit39, unit55, unit41, unit75, unit77, unit76, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c736
  have unit22 : ¬ (z 22 = true) := by
    simpa only [unit58, unit39, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c126
  have unit56 : (z 56 = true) := by
    simpa only [unit75, unit58, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c95
  have unit60 : (z 60 = true) := by
    simpa only [unit77, unit58, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c167
  have unit59 : ¬ (z 59 = true) := by
    simpa only [unit58, unit55, unit41, unit74, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c726
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit55, unit56, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c22
  have unit62 : (z 62 = true) := by
    simpa only [unit61, unit73, unit60, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c242
  have unit42 : (z 42 = true) := by
    simpa only [unit59, unit60, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c204
  have unit57 : (z 57 = true) := by
    simpa only [unit58, unit59, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c129
  have unit71 : (z 71 = true) := by
    simpa only [unit72, unit55, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c609
  have unit43 : (z 43 = true) := by
    simpa only [unit42, unit60, unit41, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c200
  have unit44 : (z 44 = true) := by
    simpa only [unit43, unit61, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c234
  have unit23 : ¬ (z 23 = true) := by
    simpa only [unit59, unit40, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c162
  have unit38 : (z 38 = true) := by
    simpa only [unit39, unit57, unit40, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c91
  have unit63 : ¬ (z 63 = true) := by
    simpa only [unit74, unit44, unit61, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c274
  have unit45 : (z 45 = true) := by
    simpa only [unit44, unit62, unit43, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c268
  have unit21 : (z 21 = true) := by
    simpa only [unit22, unit23, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c113
  have unit24 : (z 24 = true) := by
    simpa only [unit23, unit22, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c149
  have unit37 : (z 37 = true) := by
    simpa only [unit38, unit56, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c55
  have unit64 : ¬ (z 64 = true) := by
    simpa only [unit63, unit62, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c304
  have unit20 : ¬ (z 20 = true) := by
    simpa only [unit22, unit21, unit39, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c84
  have unit19 : ¬ (z 19 = true) := by
    simpa only [unit20, unit21, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c42
  have unit25 : ¬ (z 25 = true) := by
    simpa only [unit23, unit24, unit42, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c191
  have unit65 : (z 65 = true) := by
    simpa only [unit64, unit63, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c337
  have unit54 : (z 54 = true) := by
    simpa only [unit19, unit37, unit38, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c16
  have unit36 : (z 36 = true) := by
    simpa only [unit19, unit20, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c5
  have unit26 : ¬ (z 26 = true) := by
    simpa only [unit25, unit24, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c220
  have unit35 : ¬ (z 35 = true) := by
    simpa only [unit19, unit36, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c600
  have unit53 : ¬ (z 53 = true) := by
    simpa only [unit72, unit36, unit37, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c606
  have unit27 : (z 27 = true) := by
    simpa only [unit26, unit25, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c253
  have unit34 : ¬ (z 34 = true) := by
    simpa only [unit35, unit36, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c560
  have unit33 : (z 33 = true) := by
    simpa only [unit34, unit35, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c525
  have unit70 : ¬ (z 70 = true) := by
    simpa only [unit53, unit72, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c579
  have unit52 : ¬ (z 52 = true) := by
    simpa only [unit53, unit54, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c568
  have unit46 : ¬ (z 46 = true) := by
    simpa only [unit63, unit27, unit44, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c300
  have unit69 : ¬ (z 69 = true) := by
    simpa only [unit70, unit71, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c542
  have unit47 : ¬ (z 47 = true) := by
    simpa only [unit46, unit45, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c330
  have unit48 : (z 48 = true) := by
    simpa only [unit47, unit46, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c363
  have unit50 : (z 50 = true) := by
    simpa only [unit69, unit52, unit33, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c501
  have unit67 : ¬ (z 67 = true) := by
    simpa only [negated, unit48, unit65, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c410
  simpa only [unit74, unit67, unit69, unit50, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c475

private theorem derive763 (z : ℕ → Bool)
    (c762 : (z 78 = true))
    (c760 : ¬ (z 77 = true))
    (c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true))
    : ¬ (z 76 = true) := by
  by_contra negated
  try simp only [not_not] at negated
  have unit78 : (z 78 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c762
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  simpa only [unit77, negated, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c174

private theorem derive764 (z : ℕ → Bool)
    (c763 : ¬ (z 76 = true))
    (c760 : ¬ (z 77 = true))
    (c345 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true))
    : (z 75 = true) := by
  by_contra negated
  have unit76 : ¬ (z 76 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c763
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  simpa only [unit76, negated, unit77, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c345

private theorem derive765 (z : ℕ → Bool)
    (c756 : ¬ (z 96 = true))
    (c762 : (z 78 = true))
    (c760 : ¬ (z 77 = true))
    (c619 : (z 96 = true) ∨ (z 77 = true) ∨ (z 73 = true) ∨ ¬ (z 72 = true))
    (c669 : (z 72 = true) ∨ (z 73 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true))
    : (z 73 = true) := by
  by_contra negated
  have unit96 : ¬ (z 96 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c756
  have unit78 : (z 78 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c762
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  have unit72 : ¬ (z 72 = true) := by
    simpa only [unit96, unit77, negated, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c619
  simpa only [unit72, negated, unit77, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c669

private theorem derive766 (z : ℕ → Bool)
    (c765 : (z 73 = true))
    (c762 : (z 78 = true))
    (c760 : ¬ (z 77 = true))
    (c212 : (z 60 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 73 = true))
    : (z 60 = true) := by
  by_contra negated
  have unit73 : (z 73 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c765
  have unit78 : (z 78 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c762
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  simpa only [negated, unit77, unit78, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c212

private theorem derive769 (z : ℕ → Bool)
    (c765 : (z 73 = true))
    (c760 : ¬ (z 77 = true))
    (c762 : (z 78 = true))
    (c620 : (z 72 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 73 = true))
    : (z 72 = true) := by
  by_contra negated
  have unit73 : (z 73 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c765
  have unit77 : ¬ (z 77 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c760
  have unit78 : (z 78 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c762
  simpa only [negated, unit77, unit78, unit73, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c620

private theorem derive771 (z : ℕ → Bool)
    (c766 : (z 60 = true))
    (c769 : (z 72 = true))
    (c764 : (z 75 = true))
    (c762 : (z 78 = true))
    (c676 : ¬ (z 60 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 78 = true))
    : False := by
  have unit60 : (z 60 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c766
  have unit72 : (z 72 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c769
  have unit75 : (z 75 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c764
  have unit78 : (z 78 = true) := by
    simpa only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c762
  simpa only [unit60, unit72, unit75, unit78, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_or, or_false] using c676

theorem windowContradiction (z : ℕ → Bool)
    (ha : ∀ t : ℤ, z (variableIndex 0 t) ||
      Bool.xor (z (variableIndex 0 (t - 1))) (z (variableIndex 0 (t + 1))) = true)
    (hf : ∀ t : ℤ, z (variableIndex 5 t) ||
      Bool.xor (z (variableIndex 5 (t - 1))) (z (variableIndex 5 (t + 1))) = true)
    (step1 : ∀ t : ℤ, Bool.xor (z (variableIndex 1 (t - 1)))
      (z (variableIndex 1 (t + 1))) =
      (!(z (variableIndex 1 t)) ||
        (z (variableIndex 0 t) && !(z (variableIndex 2 t)))))
    (step2 : ∀ t : ℤ, Bool.xor (z (variableIndex 2 (t - 1)))
      (z (variableIndex 2 (t + 1))) =
      (!(z (variableIndex 2 t)) ||
        (z (variableIndex 1 t) && !(z (variableIndex 3 t)))))
    (step3 : ∀ t : ℤ, Bool.xor (z (variableIndex 3 (t - 1)))
      (z (variableIndex 3 (t + 1))) =
      (!(z (variableIndex 3 t)) ||
        (z (variableIndex 2 t) && !(z (variableIndex 4 t)))))
    (step4 : ∀ t : ℤ, Bool.xor (z (variableIndex 4 (t - 1)))
      (z (variableIndex 4 (t + 1))) =
      (!(z (variableIndex 4 t)) ||
        (z (variableIndex 3 t) && !(z (variableIndex 5 t)))))
    (different : z 55 ≠ z 61) : False := by
  have c5 : (z 19 = true) ∨ (z 36 = true) ∨ (z 20 = true) := (ruleClauses _ _ _ _ _ (step1 0)).1
  have c6 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 20 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.1
  have c11 : (z 36 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 20 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.1
  have c12 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 36 = true) := (ruleClauses _ _ _ _ _ (step1 0)).2.2.2.2.2.2.2
  have c13 : (z 37 = true) ∨ (z 54 = true) ∨ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 0)).1
  have c14 : (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.1
  have c15 : (z 55 = true) ∨ (z 54 = true) ∨ (z 38 = true) ∨ ¬ (z 19 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.1
  have c16 : (z 19 = true) ∨ (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.1
  have c17 : (z 19 = true) ∨ (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.1
  have c18 : (z 55 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.1
  have c19 : (z 54 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 0)).2.2.2.2.2.2.1
  have c21 : (z 55 = true) ∨ (z 72 = true) ∨ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 0)).1
  have c22 : (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.1
  have c23 : (z 73 = true) ∨ (z 72 = true) ∨ (z 56 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.1
  have c24 : (z 37 = true) ∨ (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.1
  have c25 : (z 37 = true) ∨ (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.1
  have c26 : (z 73 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.1
  have c27 : (z 72 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.1
  have c28 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 0)).2.2.2.2.2.2.2
  have c29 : (z 73 = true) ∨ (z 78 = true) ∨ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 0)).1
  have c30 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.1
  have c31 : (z 91 = true) ∨ (z 78 = true) ∨ (z 74 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.1
  have c32 : (z 55 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.1
  have c33 : (z 55 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.1
  have c34 : (z 91 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.1
  have c35 : (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.2.1
  have c36 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 0)).2.2.2.2.2.2.2
  have c40 : (z 92 = true) ∨ ¬ (z 91 = true) ∨ ¬ (z 93 = true) := (endClauses _ _ _ (hf 1)).2
  have c41 : (z 20 = true) ∨ (z 19 = true) ∨ (z 21 = true) := (ruleClauses _ _ _ _ _ (step1 1)).1
  have c42 : (z 20 = true) ∨ ¬ (z 19 = true) ∨ ¬ (z 21 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.1
  have c47 : (z 19 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 21 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.1
  have c48 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 19 = true) := (ruleClauses _ _ _ _ _ (step1 1)).2.2.2.2.2.2.2
  have c49 : (z 38 = true) ∨ (z 37 = true) ∨ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 1)).1
  have c50 : (z 38 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.1
  have c51 : (z 56 = true) ∨ (z 37 = true) ∨ (z 39 = true) ∨ ¬ (z 20 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.1
  have c52 : (z 20 = true) ∨ (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.1
  have c53 : (z 20 = true) ∨ (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.1
  have c54 : (z 56 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 37 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.1
  have c55 : (z 37 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.1
  have c56 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 1)).2.2.2.2.2.2.2
  have c57 : (z 56 = true) ∨ (z 55 = true) ∨ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 1)).1
  have c58 : (z 56 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.1
  have c59 : (z 74 = true) ∨ (z 55 = true) ∨ (z 57 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.1
  have c60 : (z 38 = true) ∨ (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.1
  have c61 : (z 38 = true) ∨ (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.1
  have c62 : (z 74 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 55 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.1
  have c63 : (z 55 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.1
  have c64 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 1)).2.2.2.2.2.2.2
  have c65 : (z 74 = true) ∨ (z 73 = true) ∨ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 1)).1
  have c66 : (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.1
  have c68 : (z 56 = true) ∨ (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.1
  have c71 : (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 1)).2.2.2.2.2.2.1
  have c75 : (z 93 = true) ∨ (z 92 = true) ∨ (z 94 = true) := (endClauses _ _ _ (hf 2)).1
  have c77 : (z 21 = true) ∨ (z 20 = true) ∨ (z 22 = true) := (ruleClauses _ _ _ _ _ (step1 2)).1
  have c78 : (z 21 = true) ∨ ¬ (z 20 = true) ∨ ¬ (z 22 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.1
  have c83 : (z 20 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 22 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.1
  have c84 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 20 = true) := (ruleClauses _ _ _ _ _ (step1 2)).2.2.2.2.2.2.2
  have c85 : (z 39 = true) ∨ (z 38 = true) ∨ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 2)).1
  have c86 : (z 39 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.1
  have c88 : (z 21 = true) ∨ (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.1
  have c89 : (z 21 = true) ∨ (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.1
  have c90 : (z 57 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 38 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.1
  have c91 : (z 38 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.1
  have c92 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 38 = true) := (ruleClauses _ _ _ _ _ (step2 2)).2.2.2.2.2.2.2
  have c93 : (z 57 = true) ∨ (z 56 = true) ∨ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 2)).1
  have c94 : (z 57 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.1
  have c95 : (z 75 = true) ∨ (z 56 = true) ∨ (z 58 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.1
  have c96 : (z 39 = true) ∨ (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.1
  have c97 : (z 39 = true) ∨ (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.1
  have c98 : (z 75 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 56 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.1
  have c99 : (z 56 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.1
  have c100 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 56 = true) := (ruleClauses _ _ _ _ _ (step3 2)).2.2.2.2.2.2.2
  have c101 : (z 75 = true) ∨ (z 74 = true) ∨ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 2)).1
  have c102 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.1
  have c103 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.1
  have c106 : (z 93 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.1
  have c108 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 2)).2.2.2.2.2.2.2
  have c111 : (z 94 = true) ∨ (z 93 = true) ∨ (z 95 = true) := (endClauses _ _ _ (hf 3)).1
  have c112 : (z 94 = true) ∨ ¬ (z 93 = true) ∨ ¬ (z 95 = true) := (endClauses _ _ _ (hf 3)).2
  have c113 : (z 22 = true) ∨ (z 21 = true) ∨ (z 23 = true) := (ruleClauses _ _ _ _ _ (step1 3)).1
  have c114 : (z 22 = true) ∨ ¬ (z 21 = true) ∨ ¬ (z 23 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.1
  have c119 : (z 21 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 23 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.1
  have c120 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 21 = true) := (ruleClauses _ _ _ _ _ (step1 3)).2.2.2.2.2.2.2
  have c121 : (z 40 = true) ∨ (z 39 = true) ∨ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 3)).1
  have c122 : (z 40 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.1
  have c124 : (z 22 = true) ∨ (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.1
  have c125 : (z 22 = true) ∨ (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.1
  have c126 : (z 58 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 39 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.1
  have c127 : (z 39 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.1
  have c128 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 39 = true) := (ruleClauses _ _ _ _ _ (step2 3)).2.2.2.2.2.2.2
  have c129 : (z 58 = true) ∨ (z 57 = true) ∨ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 3)).1
  have c130 : (z 58 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.1
  have c131 : (z 76 = true) ∨ (z 57 = true) ∨ (z 59 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.1
  have c132 : (z 40 = true) ∨ (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.1
  have c133 : (z 40 = true) ∨ (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.1
  have c134 : (z 76 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 57 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.1
  have c135 : (z 57 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.1
  have c136 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 57 = true) := (ruleClauses _ _ _ _ _ (step3 3)).2.2.2.2.2.2.2
  have c137 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 3)).1
  have c138 : (z 76 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.1
  have c139 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.1
  have c142 : (z 94 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.1
  have c143 : (z 75 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.1
  have c144 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 3)).2.2.2.2.2.2.2
  have c148 : (z 95 = true) ∨ ¬ (z 94 = true) ∨ ¬ (z 96 = true) := (endClauses _ _ _ (hf 4)).2
  have c149 : (z 23 = true) ∨ (z 22 = true) ∨ (z 24 = true) := (ruleClauses _ _ _ _ _ (step1 4)).1
  have c150 : (z 23 = true) ∨ ¬ (z 22 = true) ∨ ¬ (z 24 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.1
  have c155 : (z 22 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 24 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.1
  have c156 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 22 = true) := (ruleClauses _ _ _ _ _ (step1 4)).2.2.2.2.2.2.2
  have c157 : (z 41 = true) ∨ (z 40 = true) ∨ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 4)).1
  have c158 : (z 41 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.1
  have c159 : (z 59 = true) ∨ (z 40 = true) ∨ (z 42 = true) ∨ ¬ (z 23 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.1
  have c160 : (z 23 = true) ∨ (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.1
  have c161 : (z 23 = true) ∨ (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.1
  have c162 : (z 59 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 40 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.1
  have c163 : (z 40 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.1
  have c164 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 40 = true) := (ruleClauses _ _ _ _ _ (step2 4)).2.2.2.2.2.2.2
  have c165 : (z 59 = true) ∨ (z 58 = true) ∨ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 4)).1
  have c166 : (z 59 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.1
  have c167 : (z 77 = true) ∨ (z 58 = true) ∨ (z 60 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.1
  have c168 : (z 41 = true) ∨ (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.1
  have c169 : (z 41 = true) ∨ (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.1
  have c170 : (z 77 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 58 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.1
  have c171 : (z 58 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.1
  have c172 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 58 = true) := (ruleClauses _ _ _ _ _ (step3 4)).2.2.2.2.2.2.2
  have c173 : (z 77 = true) ∨ (z 76 = true) ∨ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 4)).1
  have c174 : (z 77 = true) ∨ ¬ (z 76 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.1
  have c177 : (z 59 = true) ∨ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.1
  have c179 : (z 76 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.1
  have c180 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 95 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 4)).2.2.2.2.2.2.2
  have c183 : (z 96 = true) ∨ (z 95 = true) ∨ (z 91 = true) := (endClauses _ _ _ (hf 5)).1
  have c185 : (z 24 = true) ∨ (z 23 = true) ∨ (z 25 = true) := (ruleClauses _ _ _ _ _ (step1 5)).1
  have c186 : (z 24 = true) ∨ ¬ (z 23 = true) ∨ ¬ (z 25 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.1
  have c191 : (z 23 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 25 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.1
  have c192 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 23 = true) := (ruleClauses _ _ _ _ _ (step1 5)).2.2.2.2.2.2.2
  have c193 : (z 42 = true) ∨ (z 41 = true) ∨ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 5)).1
  have c194 : (z 42 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.1
  have c195 : (z 60 = true) ∨ (z 41 = true) ∨ (z 43 = true) ∨ ¬ (z 24 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.1
  have c196 : (z 24 = true) ∨ (z 41 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.1
  have c197 : (z 24 = true) ∨ (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.1
  have c198 : (z 60 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 41 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.1
  have c200 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 41 = true) := (ruleClauses _ _ _ _ _ (step2 5)).2.2.2.2.2.2.2
  have c201 : (z 60 = true) ∨ (z 59 = true) ∨ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 5)).1
  have c202 : (z 60 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.1
  have c203 : (z 78 = true) ∨ (z 59 = true) ∨ (z 61 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.1
  have c204 : (z 42 = true) ∨ (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.1
  have c205 : (z 42 = true) ∨ (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.1
  have c206 : (z 78 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 59 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.1
  have c207 : (z 59 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.1
  have c208 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 59 = true) := (ruleClauses _ _ _ _ _ (step3 5)).2.2.2.2.2.2.2
  have c209 : (z 78 = true) ∨ (z 77 = true) ∨ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 5)).1
  have c210 : (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.1
  have c212 : (z 60 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.1
  have c213 : (z 60 = true) ∨ (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.1
  have c214 : (z 96 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.1
  have c215 : (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.1
  have c216 : (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 96 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 5)).2.2.2.2.2.2.2
  have c219 : (z 25 = true) ∨ (z 24 = true) ∨ (z 26 = true) := (ruleClauses _ _ _ _ _ (step1 6)).1
  have c220 : (z 25 = true) ∨ ¬ (z 24 = true) ∨ ¬ (z 26 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.1
  have c225 : (z 24 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 26 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.1
  have c226 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 24 = true) := (ruleClauses _ _ _ _ _ (step1 6)).2.2.2.2.2.2.2
  have c227 : (z 43 = true) ∨ (z 42 = true) ∨ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 6)).1
  have c228 : (z 43 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.1
  have c229 : (z 61 = true) ∨ (z 42 = true) ∨ (z 44 = true) ∨ ¬ (z 25 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.1
  have c230 : (z 25 = true) ∨ (z 42 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.1
  have c231 : (z 25 = true) ∨ (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.1
  have c232 : (z 61 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 42 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.1
  have c233 : (z 42 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.1
  have c234 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 42 = true) := (ruleClauses _ _ _ _ _ (step2 6)).2.2.2.2.2.2.2
  have c235 : (z 61 = true) ∨ (z 60 = true) ∨ (z 62 = true) := (ruleClauses _ _ _ _ _ (step3 6)).1
  have c236 : (z 61 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.1
  have c237 : (z 73 = true) ∨ (z 60 = true) ∨ (z 62 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.1
  have c238 : (z 43 = true) ∨ (z 60 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.1
  have c240 : (z 73 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 60 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.1
  have c242 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 60 = true) := (ruleClauses _ _ _ _ _ (step3 6)).2.2.2.2.2.2.2
  have c245 : (z 91 = true) ∨ (z 78 = true) ∨ (z 74 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.1
  have c246 : (z 61 = true) ∨ (z 78 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.1
  have c247 : (z 61 = true) ∨ (z 74 = true) ∨ ¬ (z 73 = true) ∨ ¬ (z 78 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.1
  have c248 : (z 91 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 74 = true) := (ruleClauses _ _ _ _ _ (step4 6)).2.2.2.2.2.1
  have c253 : (z 26 = true) ∨ (z 25 = true) ∨ (z 27 = true) := (ruleClauses _ _ _ _ _ (step1 7)).1
  have c254 : (z 26 = true) ∨ ¬ (z 25 = true) ∨ ¬ (z 27 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.1
  have c259 : (z 25 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 27 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.1
  have c260 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 25 = true) := (ruleClauses _ _ _ _ _ (step1 7)).2.2.2.2.2.2.2
  have c261 : (z 44 = true) ∨ (z 43 = true) ∨ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 7)).1
  have c262 : (z 44 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.1
  have c263 : (z 62 = true) ∨ (z 43 = true) ∨ (z 45 = true) ∨ ¬ (z 26 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.1
  have c264 : (z 26 = true) ∨ (z 43 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.1
  have c265 : (z 26 = true) ∨ (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.1
  have c266 : (z 62 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 43 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.1
  have c268 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 43 = true) := (ruleClauses _ _ _ _ _ (step2 7)).2.2.2.2.2.2.2
  have c269 : (z 62 = true) ∨ (z 61 = true) ∨ (z 63 = true) := (ruleClauses _ _ _ _ _ (step3 7)).1
  have c270 : (z 62 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.1
  have c271 : (z 74 = true) ∨ (z 61 = true) ∨ (z 63 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.1
  have c272 : (z 44 = true) ∨ (z 61 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.1
  have c273 : (z 44 = true) ∨ (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.1
  have c274 : (z 74 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 61 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.1
  have c276 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 61 = true) := (ruleClauses _ _ _ _ _ (step3 7)).2.2.2.2.2.2.2
  have c280 : (z 62 = true) ∨ (z 73 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 75 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.1
  have c284 : (z 75 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 92 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 7)).2.2.2.2.2.2.2
  have c287 : (z 27 = true) ∨ (z 26 = true) ∨ (z 28 = true) := (ruleClauses _ _ _ _ _ (step1 8)).1
  have c288 : (z 27 = true) ∨ ¬ (z 26 = true) ∨ ¬ (z 28 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.1
  have c293 : (z 26 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 28 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.1
  have c294 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 26 = true) := (ruleClauses _ _ _ _ _ (step1 8)).2.2.2.2.2.2.2
  have c295 : (z 45 = true) ∨ (z 44 = true) ∨ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 8)).1
  have c296 : (z 45 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.1
  have c297 : (z 63 = true) ∨ (z 44 = true) ∨ (z 46 = true) ∨ ¬ (z 27 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.1
  have c298 : (z 27 = true) ∨ (z 44 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.1
  have c299 : (z 27 = true) ∨ (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.1
  have c300 : (z 63 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 44 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.1
  have c302 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 44 = true) := (ruleClauses _ _ _ _ _ (step2 8)).2.2.2.2.2.2.2
  have c303 : (z 63 = true) ∨ (z 62 = true) ∨ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 8)).1
  have c304 : (z 63 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.1
  have c305 : (z 75 = true) ∨ (z 62 = true) ∨ (z 64 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.1
  have c306 : (z 45 = true) ∨ (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.1
  have c308 : (z 75 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 62 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.1
  have c309 : (z 62 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.1
  have c310 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 62 = true) := (ruleClauses _ _ _ _ _ (step3 8)).2.2.2.2.2.2.2
  have c313 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 63 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.1
  have c316 : (z 93 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 8)).2.2.2.2.2.1
  have c321 : (z 28 = true) ∨ (z 27 = true) ∨ (z 29 = true) := (ruleClauses _ _ _ _ _ (step1 9)).1
  have c322 : (z 28 = true) ∨ ¬ (z 27 = true) ∨ ¬ (z 29 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.1
  have c327 : (z 27 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 29 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.1
  have c328 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 27 = true) := (ruleClauses _ _ _ _ _ (step1 9)).2.2.2.2.2.2.2
  have c329 : (z 46 = true) ∨ (z 45 = true) ∨ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 9)).1
  have c330 : (z 46 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.1
  have c331 : (z 64 = true) ∨ (z 45 = true) ∨ (z 47 = true) ∨ ¬ (z 28 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.1
  have c332 : (z 28 = true) ∨ (z 45 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.1
  have c333 : (z 28 = true) ∨ (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.1
  have c334 : (z 64 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 45 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.1
  have c335 : (z 45 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.1
  have c336 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 45 = true) := (ruleClauses _ _ _ _ _ (step2 9)).2.2.2.2.2.2.2
  have c337 : (z 64 = true) ∨ (z 63 = true) ∨ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 9)).1
  have c338 : (z 64 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.1
  have c339 : (z 76 = true) ∨ (z 63 = true) ∨ (z 65 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.1
  have c340 : (z 46 = true) ∨ (z 63 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.1
  have c342 : (z 76 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 63 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 9)).2.2.2.2.2.1
  have c345 : (z 76 = true) ∨ (z 75 = true) ∨ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 9)).1
  have c347 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.1
  have c350 : (z 94 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 9)).2.2.2.2.2.1
  have c355 : (z 29 = true) ∨ (z 28 = true) ∨ (z 30 = true) := (ruleClauses _ _ _ _ _ (step1 10)).1
  have c356 : (z 29 = true) ∨ ¬ (z 28 = true) ∨ ¬ (z 30 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.1
  have c361 : (z 28 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 30 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.1
  have c362 : (z 30 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 28 = true) := (ruleClauses _ _ _ _ _ (step1 10)).2.2.2.2.2.2.2
  have c363 : (z 47 = true) ∨ (z 46 = true) ∨ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 10)).1
  have c364 : (z 47 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.1
  have c365 : (z 65 = true) ∨ (z 46 = true) ∨ (z 48 = true) ∨ ¬ (z 29 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.1
  have c366 : (z 29 = true) ∨ (z 46 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.1
  have c367 : (z 29 = true) ∨ (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.1
  have c368 : (z 65 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 46 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.1
  have c369 : (z 46 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.1
  have c370 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 46 = true) := (ruleClauses _ _ _ _ _ (step2 10)).2.2.2.2.2.2.2
  have c371 : (z 65 = true) ∨ (z 64 = true) ∨ (z 66 = true) := (ruleClauses _ _ _ _ _ (step3 10)).1
  have c372 : (z 65 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.1
  have c373 : (z 77 = true) ∨ (z 64 = true) ∨ (z 66 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.1
  have c374 : (z 47 = true) ∨ (z 64 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.1
  have c375 : (z 47 = true) ∨ (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.1
  have c376 : (z 77 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 64 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.1
  have c378 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 64 = true) := (ruleClauses _ _ _ _ _ (step3 10)).2.2.2.2.2.2.2
  have c383 : (z 65 = true) ∨ (z 78 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 76 = true) := (ruleClauses _ _ _ _ _ (step4 10)).2.2.2.2.1
  have c389 : (z 30 = true) ∨ (z 29 = true) ∨ (z 31 = true) := (ruleClauses _ _ _ _ _ (step1 11)).1
  have c390 : (z 30 = true) ∨ ¬ (z 29 = true) ∨ ¬ (z 31 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.1
  have c395 : (z 29 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 31 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.1
  have c396 : (z 31 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 29 = true) := (ruleClauses _ _ _ _ _ (step1 11)).2.2.2.2.2.2.2
  have c397 : (z 48 = true) ∨ (z 47 = true) ∨ (z 49 = true) := (ruleClauses _ _ _ _ _ (step2 11)).1
  have c398 : (z 48 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.1
  have c399 : (z 66 = true) ∨ (z 47 = true) ∨ (z 49 = true) ∨ ¬ (z 30 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.1
  have c401 : (z 30 = true) ∨ (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.1
  have c402 : (z 66 = true) ∨ ¬ (z 30 = true) ∨ ¬ (z 47 = true) ∨ ¬ (z 49 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.1
  have c404 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 47 = true) := (ruleClauses _ _ _ _ _ (step2 11)).2.2.2.2.2.2.2
  have c405 : (z 66 = true) ∨ (z 65 = true) ∨ (z 67 = true) := (ruleClauses _ _ _ _ _ (step3 11)).1
  have c406 : (z 66 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.1
  have c407 : (z 78 = true) ∨ (z 65 = true) ∨ (z 67 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.1
  have c408 : (z 48 = true) ∨ (z 65 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.1
  have c409 : (z 48 = true) ∨ (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.1
  have c410 : (z 78 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 65 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.1
  have c412 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 65 = true) := (ruleClauses _ _ _ _ _ (step3 11)).2.2.2.2.2.2.2
  have c423 : (z 31 = true) ∨ (z 30 = true) ∨ (z 32 = true) := (ruleClauses _ _ _ _ _ (step1 12)).1
  have c429 : (z 30 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 32 = true) := (ruleClauses _ _ _ _ _ (step1 12)).2.2.2.2.2.2.1
  have c432 : (z 49 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.1
  have c433 : (z 67 = true) ∨ (z 48 = true) ∨ (z 50 = true) ∨ ¬ (z 31 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.1
  have c434 : (z 31 = true) ∨ (z 48 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.1
  have c435 : (z 31 = true) ∨ (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.1
  have c436 : (z 67 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 48 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.1
  have c437 : (z 48 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.1
  have c438 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 48 = true) := (ruleClauses _ _ _ _ _ (step2 12)).2.2.2.2.2.2.2
  have c439 : (z 67 = true) ∨ (z 66 = true) ∨ (z 68 = true) := (ruleClauses _ _ _ _ _ (step3 12)).1
  have c440 : (z 67 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.1
  have c441 : (z 73 = true) ∨ (z 66 = true) ∨ (z 68 = true) ∨ ¬ (z 49 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.1
  have c442 : (z 49 = true) ∨ (z 66 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.1
  have c443 : (z 49 = true) ∨ (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 66 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.1
  have c444 : (z 73 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 66 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step3 12)).2.2.2.2.2.1
  have c457 : (z 32 = true) ∨ (z 31 = true) ∨ (z 33 = true) := (ruleClauses _ _ _ _ _ (step1 13)).1
  have c458 : (z 32 = true) ∨ ¬ (z 31 = true) ∨ ¬ (z 33 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.1
  have c463 : (z 31 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 33 = true) := (ruleClauses _ _ _ _ _ (step1 13)).2.2.2.2.2.2.1
  have c465 : (z 50 = true) ∨ (z 49 = true) ∨ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 13)).1
  have c466 : (z 50 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.1
  have c467 : (z 68 = true) ∨ (z 49 = true) ∨ (z 51 = true) ∨ ¬ (z 32 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.1
  have c469 : (z 32 = true) ∨ (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 49 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.1
  have c470 : (z 68 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 49 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.1
  have c471 : (z 49 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.1
  have c472 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 49 = true) := (ruleClauses _ _ _ _ _ (step2 13)).2.2.2.2.2.2.2
  have c473 : (z 68 = true) ∨ (z 67 = true) ∨ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 13)).1
  have c474 : (z 68 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.1
  have c475 : (z 74 = true) ∨ (z 67 = true) ∨ (z 69 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.1
  have c476 : (z 50 = true) ∨ (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.1
  have c477 : (z 50 = true) ∨ (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 67 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.1
  have c478 : (z 74 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 67 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.1
  have c479 : (z 67 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 74 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 13)).2.2.2.2.2.2.1
  have c491 : (z 33 = true) ∨ (z 32 = true) ∨ (z 34 = true) := (ruleClauses _ _ _ _ _ (step1 14)).1
  have c492 : (z 33 = true) ∨ ¬ (z 32 = true) ∨ ¬ (z 34 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.1
  have c497 : (z 32 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 34 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.1
  have c498 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 32 = true) := (ruleClauses _ _ _ _ _ (step1 14)).2.2.2.2.2.2.2
  have c499 : (z 51 = true) ∨ (z 50 = true) ∨ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 14)).1
  have c500 : (z 51 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.1
  have c501 : (z 69 = true) ∨ (z 50 = true) ∨ (z 52 = true) ∨ ¬ (z 33 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.1
  have c502 : (z 33 = true) ∨ (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.1
  have c503 : (z 33 = true) ∨ (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 50 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.1
  have c504 : (z 69 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 50 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.1
  have c505 : (z 50 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 14)).2.2.2.2.2.2.1
  have c507 : (z 69 = true) ∨ (z 68 = true) ∨ (z 70 = true) := (ruleClauses _ _ _ _ _ (step3 14)).1
  have c508 : (z 69 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.1
  have c509 : (z 75 = true) ∨ (z 68 = true) ∨ (z 70 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.1
  have c511 : (z 51 = true) ∨ (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 68 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.1
  have c512 : (z 75 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 68 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.1
  have c513 : (z 68 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 75 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step3 14)).2.2.2.2.2.2.1
  have c517 : (z 93 = true) ∨ (z 74 = true) ∨ (z 76 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step4 14)).2.2.1
  have c525 : (z 34 = true) ∨ (z 33 = true) ∨ (z 35 = true) := (ruleClauses _ _ _ _ _ (step1 15)).1
  have c526 : (z 34 = true) ∨ ¬ (z 33 = true) ∨ ¬ (z 35 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.1
  have c531 : (z 33 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 35 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.1
  have c532 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 33 = true) := (ruleClauses _ _ _ _ _ (step1 15)).2.2.2.2.2.2.2
  have c533 : (z 52 = true) ∨ (z 51 = true) ∨ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 15)).1
  have c534 : (z 52 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.1
  have c535 : (z 70 = true) ∨ (z 51 = true) ∨ (z 53 = true) ∨ ¬ (z 34 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.1
  have c536 : (z 34 = true) ∨ (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.1
  have c537 : (z 34 = true) ∨ (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.1
  have c538 : (z 70 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 51 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.1
  have c539 : (z 51 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.1
  have c540 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 51 = true) := (ruleClauses _ _ _ _ _ (step2 15)).2.2.2.2.2.2.2
  have c541 : (z 70 = true) ∨ (z 69 = true) ∨ (z 71 = true) := (ruleClauses _ _ _ _ _ (step3 15)).1
  have c542 : (z 70 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.1
  have c543 : (z 76 = true) ∨ (z 69 = true) ∨ (z 71 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.1
  have c544 : (z 52 = true) ∨ (z 69 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.1
  have c545 : (z 52 = true) ∨ (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 69 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.1
  have c546 : (z 76 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 69 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step3 15)).2.2.2.2.2.1
  have c551 : (z 94 = true) ∨ (z 75 = true) ∨ (z 77 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step4 15)).2.2.1
  have c559 : (z 35 = true) ∨ (z 34 = true) ∨ (z 36 = true) := (ruleClauses _ _ _ _ _ (step1 16)).1
  have c560 : (z 35 = true) ∨ ¬ (z 34 = true) ∨ ¬ (z 36 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.1
  have c565 : (z 34 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 36 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.1
  have c566 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 34 = true) := (ruleClauses _ _ _ _ _ (step1 16)).2.2.2.2.2.2.2
  have c567 : (z 53 = true) ∨ (z 52 = true) ∨ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 16)).1
  have c568 : (z 53 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.1
  have c569 : (z 71 = true) ∨ (z 52 = true) ∨ (z 54 = true) ∨ ¬ (z 35 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.1
  have c570 : (z 35 = true) ∨ (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.1
  have c571 : (z 35 = true) ∨ (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.1
  have c572 : (z 71 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 52 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.1
  have c573 : (z 52 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.1
  have c574 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 52 = true) := (ruleClauses _ _ _ _ _ (step2 16)).2.2.2.2.2.2.2
  have c575 : (z 71 = true) ∨ (z 70 = true) ∨ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 16)).1
  have c576 : (z 71 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.1
  have c577 : (z 77 = true) ∨ (z 70 = true) ∨ (z 72 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.1
  have c578 : (z 53 = true) ∨ (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.1
  have c579 : (z 53 = true) ∨ (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 70 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.1
  have c580 : (z 77 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 70 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.1
  have c581 : (z 70 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step3 16)).2.2.2.2.2.2.1
  have c593 : (z 36 = true) ∨ (z 35 = true) ∨ (z 19 = true) := (ruleClauses _ _ _ _ _ (step1 17)).1
  have c594 : (z 36 = true) ∨ ¬ (z 35 = true) ∨ ¬ (z 19 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.1
  have c599 : (z 35 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 19 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.1
  have c600 : (z 19 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 35 = true) := (ruleClauses _ _ _ _ _ (step1 17)).2.2.2.2.2.2.2
  have c601 : (z 54 = true) ∨ (z 53 = true) ∨ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 17)).1
  have c602 : (z 54 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.1
  have c603 : (z 72 = true) ∨ (z 53 = true) ∨ (z 37 = true) ∨ ¬ (z 36 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.1
  have c604 : (z 36 = true) ∨ (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.1
  have c605 : (z 36 = true) ∨ (z 37 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 53 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.1
  have c606 : (z 72 = true) ∨ ¬ (z 36 = true) ∨ ¬ (z 53 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.1
  have c607 : (z 53 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 37 = true) := (ruleClauses _ _ _ _ _ (step2 17)).2.2.2.2.2.2.1
  have c609 : (z 72 = true) ∨ (z 71 = true) ∨ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 17)).1
  have c610 : (z 72 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.1
  have c611 : (z 78 = true) ∨ (z 71 = true) ∨ (z 55 = true) ∨ ¬ (z 54 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.1
  have c613 : (z 54 = true) ∨ (z 55 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 71 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.1
  have c614 : (z 78 = true) ∨ ¬ (z 54 = true) ∨ ¬ (z 71 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.1
  have c615 : (z 71 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 55 = true) := (ruleClauses _ _ _ _ _ (step3 17)).2.2.2.2.2.2.1
  have c619 : (z 96 = true) ∨ (z 77 = true) ∨ (z 73 = true) ∨ ¬ (z 72 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.1
  have c620 : (z 72 = true) ∨ (z 77 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.1
  have c621 : (z 72 = true) ∨ (z 73 = true) ∨ ¬ (z 78 = true) ∨ ¬ (z 77 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.1
  have c622 : (z 96 = true) ∨ ¬ (z 72 = true) ∨ ¬ (z 77 = true) ∨ ¬ (z 73 = true) := (ruleClauses _ _ _ _ _ (step4 17)).2.2.2.2.2.1
  have c625 : (z 55 = true) ∨ (z 61 = true) := (differenceClauses _ _ different).1
  have c626 : ¬ (z 55 = true) ∨ ¬ (z 61 = true) := (differenceClauses _ _ different).2
  have c627 := derive627 z c626 c28 c64 c100 c136 c172 c208
  have c628 := derive628 z c627 c625 c22 c57 c99 c130 c165 c207
  have c629 := derive629 z c626 c21 c63 c94 c129 c171 c202
  have c630 := derive630 z c628 c629 c625 c27 c58 c93 c135 c166 c201
  have c631 := derive631 z c179 c216 c143 c36 c630
  have c633 := derive633 z c14 c88 c398 c570 c534 c605 c600 c469 c565 c42 c492 c84 c463 c120 c429 c156 c395 c198 c361 c261 c334
  have c634 := derive634 z c603 c533 c503 c470 c497 c526 c559
  have c635 := derive635 z c13 c569 c52 c90 c48 c6 c593
  have c636 := derive636 z c235 c310 c337 c271 c406 c374 c443 c398 c438 c634 c633
  have c637 := derive637 z c201 c164 c235 c625 c610 c575 c508 c543 c473 c635 c14 c88 c636 c304 c272 c228 c232 c198 c185 c114 c156
  have c638 := derive638 z c235 c304 c272 c228 c232 c268 c198 c302 c219 c336 c342 c259 c376 c288 c405 c442 c321 c398 c368
  have c639 := derive639 z c478 c406 c505 c444 c465
  have c640 := derive640 z c198 c231 c262 c225 c331 c254 c287
  have c641 := derive641 z c155 c119 c83 c90 c13 c572 c605 c599 c6
  have c642 := derive642 z c201 c169 c235 c625 c610 c575 c30 c174 c137 c94 c132 c23 c127 c164 c637 c545 c513 c638 c310 c337 c271 c639 c412 c476 c373 c500 c540 c640 c197 c261 c641 c191 c220 c253 c293 c297 c333
  have c643 := derive643 z c58 c62 c134 c24 c50 c85
  have c644 := derive644 z c575 c185 c219 c114 c83 c47 c11 c606 c568 c545 c508 c473 c406 c374 c334 c330 c294 c298
  have c645 := derive645 z c157 c89 c625 c19 c235 c610 c575 c228 c261 c195 c272 c304 c337 c644 c186 c149 c83 c47 c11 c606 c599 c568 c533 c545 c508 c473 c406 c443 c466 c470 c503 c497 c526
  have c646 := derive646 z c625 c19 c610 c575 c191 c232 c114 c272 c83 c304 c337 c47 c11 c606 c599 c568 c533 c545 c508 c473 c406 c443 c466 c470 c503 c497 c526
  have c647 := derive647 z c625 c19 c235 c610 c575 c89 c157 c645 c196 c646 c192 c220 c231 c150 c253 c265 c271 c84 c302 c293 c310 c42 c336 c322 c5 c376 c355 c367 c606 c600 c402 c568 c560 c432 c545 c525 c501
  have c648 := derive648 z c625 c610 c575 c30 c174 c137 c201 c235 c643 c642 c167 c93 c24 c61 c19 c56 c647 c125 c158 c90 c193 c78 c119 c41 c150 c185 c12 c225 c229 c604 c594 c254 c265 c271 c570 c299 c310 c543 c539 c336 c342 c505 c376 c478 c405
  have c649 := derive649 z c174 c137 c625 c648 c208 c166 c129 c58 c100
  have c650 := derive650 z c137 c100 c134 c60 c170 c121 c92
  have c651 := derive651 z c122 c85
  have c652 := derive652 z c49 c651 c124 c609 c156 c185 c120 c225 c78 c254 c265 c41 c287 c299 c327 c12 c15 c336 c356 c367 c604 c376 c401 c577 c573 c441 c546 c508
  have c653 := derive653 z c579 c544 c574 c606 c17 c42 c11
  have c654 := derive654 z c398 c402 c366 c362 c322
  have c655 := derive655 z c303 c651 c609 c124 c49 c652 c150 c192 c119 c226 c260 c266 c300 c329 c340 c376 c405 c654 c442 c474 c507 c653
  have c656 := derive656 z c649 c626 c609 c21 c30 c174 c207 c650 c59 c94 c168 c651 c164 c200 c234 c240 c274 c303 c655 c50 c126 c88 c13 c114 c84 c149 c191 c42 c220 c5 c253 c265 c603 c300 c293 c577 c573 c330 c340 c322 c546 c372 c355 c508 c399 c441
  have c657 := derive657 z c264 c259 c288 c299 c321 c333 c339 c361 c390 c370 c406 c401 c423 c435 c439 c463 c475 c472 c503 c546
  have c658 := derive658 z c304 c86 c609 c228 c161 c657 c296 c263 c329 c340 c253 c219 c654 c405 c155 c442 c119 c474 c507 c83 c579 c544 c47 c574 c18
  have c659 := derive659 z c86 c21 c55 c609 c658 c227 c261 c162 c197 c150 c220 c113 c84 c253 c42 c297 c293 c5 c16 c336 c339 c322 c606 c600 c406 c355 c579 c568 c560 c439 c402 c542 c533 c525 c471 c501
  have c660 := derive660 z c21 c165 c94 c60 c133 c86 c128 c304 c237 c659 c372 c376 c340 c336 c296 c261
  have c661 := derive661 z c626 c21 c202 c165 c94 c60 c133 c86 c128 c137 c660 c309 c274 c238 c194 c234
  have c662 := derive662 z c310 c270
  have c663 := derive663 z c626 c21 c202 c165 c94 c60 c133 c86 c128 c137 c661 c662 c303 c238 c273 c233 c198 c162 c185
  have c664 := derive664 z c86 c202 c165 c128 c626 c238 c304 c273 c233 c198 c337 c268 c162 c225 c149 c254 c120 c287 c299 c327 c78 c334 c356 c41 c374 c364 c389 c18 c406 c433 c602 c567 c475 c546
  have c665 := derive665 z c477 c442 c472 c504 c537 c560 c531
  have c666 := derive666 z c665 c405 c340 c375 c335 c300 c264 c260
  have c667 := derive667 z c86 c21 c55 c609 c228 c161 c186 c155 c119 c83 c47 c18 c11 c602 c567 c579 c546 c507 c666 c372 c376 c444 c340 c364 c397
  have c668 := derive668 z c663 c626 c21 c202 c165 c94 c60 c133 c86 c55 c128 c609 c664 c237 c303 c667 c227 c162 c197 c191
  have c669 := derive669 z c30 c174 c649 c626 c21 c656 c202 c165 c94 c133 c60 c86 c128 c668 c270 c274 c238 c194 c234
  have c670 := derive670 z c626 c202 c22 c165 c57 c99
  have c671 := derive671 z c58 c62 c100 c134 c169 c122 c85
  have c672 := derive672 z c201 c625 c169 c94 c132 c127 c25 c164 c54 c50 c228 c232 c90 c198 c77 c185 c156
  have c673 := derive673 z c167 c93 c26 c61 c55 c86 c121
  have c674 := derive674 z c137 c670 c625 c201 c671 c673 c235 c672 c272
  have c675 := derive675 z c625 c208 c166 c129 c58 c100
  have c676 := derive676 z c675 c626 c207 c22 c57 c130 c99
  have c677 := derive677 z c631 c174 c215 c137 c30 c669 c676 c670 c674 c625 c201 c235 c271 c615 c671 c304 c673 c169 c94 c132 c127 c25 c164 c54 c50 c19 c90 c607 c77 c41 c573 c580 c119 c150 c12 c546 c197 c594 c507 c640 c559 c373 c538 c444 c500 c465
  have c678 := derive678 z c625 c201 c172 c130 c93 c64
  have c679 := derive679 z c173 c138 c101 c678 c276 c303 c210 c237 c629 c626 c22 c202 c165 c57 c96 c133 c128 c91 c227 c261 c162 c197 c150 c191 c113 c84 c220 c42 c52 c253 c5 c16 c297 c600 c607 c611 c336 c339 c370 c570 c378 c410 c546 c440 c473
  have c680 := derive680 z c119 c83
  have c681 := derive681 z c680 c114 c77
  have c682 := derive682 z c173 c138 c101 c678 c629 c626 c22 c57 c202 c165 c96 c133 c91 c128 c210 c276 c237 c679 c228 c161 c681 c54 c14 c613 c576 c541 c601 c78 c48 c155 c6 c186 c593 c219 c566 c569 c259 c263 c536 c288 c299 c509 c333 c339 c370 c479 c410
  have c683 := derive683 z c300 c296 c264 c220 c260
  have c684 := derive684 z c173 c138 c101 c678 c629 c626 c22 c202 c165 c57 c96 c133 c128 c91 c210 c276 c237 c303 c679 c228 c161 c681 c54 c14 c613 c601 c576 c541 c682 c114 c47 c156 c683 c340 c372 c405 c474 c511 c534 c538 c571 c594 c565
  have c685 := derive685 z c173 c138 c101 c210 c678 c626 c629 c202 c22 c165 c57 c96 c133 c91 c128 c684 c270 c238 c194 c198 c162 c234 c185 c149 c268 c225 c120 c302 c308 c254 c287 c78 c41 c342 c334 c52 c18 c12 c371 c364 c613 c602 c594 c397 c576 c559 c444 c535 c509
  have c686 := derive686 z c240 c194 c270 c232
  have c687 := derive687 z c625 c205 c166 c129 c58 c97
  have c688 := derive688 z c161 c122 c687 c626 c629 c204 c22 c171 c57 c96
  have c689 := derive689 z c173 c138 c101 c685 c688 c160 c120 c78 c150 c185 c200 c225 c254 c287 c210 c240 c686 c270 c262 c625 c203 c295 c306 c331 c171 c134 c342 c327 c94 c127 c371 c356 c367 c88 c52 c401 c407 c23 c19 c444 c614 c474 c576 c541
  have c690 := derive690 z c685 c173 c210 c138 c101 c688 c200 c240 c160 c150 c185 c225 c120 c254 c287 c78 c41 c689 c303 c269 c626 c629 c234 c206 c22 c265 c166 c95 c299 c86 c49 c339 c327 c336 c15 c356 c367 c607 c611 c389 c401 c429 c410 c573 c581 c436 c458 c539 c502
  have c691 := derive691 z c685 c173 c138 c101 c626 c629 c206 c22 c166 c95
  have c692 := derive692 z c685 c173 c138 c101 c210 c688 c200 c160 c240 c690 c113 c124 c149 c84 c191 c42 c231 c220 c5 c265 c253 c305 c293 c322 c355 c691 c625 c203 c269 c171 c134 c302 c94 c90 c342 c336 c50 c372 c405 c25 c13 c603 c402 c610 c600 c442 c570 c474 c543
  have c693 := derive693 z c203 c163 c134 c685 c173 c171 c94 c625 c127 c692 c681 c54 c25 c610 c575 c210 c200 c240 c269 c138 c114 c155 c88 c186 c14 c231 c219 c601 c635 c259 c266 c288 c543 c539 c296 c306 c321 c512 c338 c365 c474 c407
  have c694 := derive694 z c568 c641
  have c695 := derive695 z c685 c173 c210 c200 c240 c692 c625 c203 c269 c171 c163 c134 c94 c127 c681 c54 c25 c610 c575 c693 c119 c156 c90 c192 c226 c13 c232 c266 c295 c306 c342 c371 c694 c545 c508 c473 c408 c368 c364 c332 c288 c328
  have c696 := derive696 z c303 c156 c192 c226 c260 c266 c300 c329 c340 c372 c405 c654 c442 c474 c507 c576 c613 c18 c14 c53 c78 c47
  have c697 := derive697 z c692 c685 c173 c138 c101 c210 c200 c240 c695 c626 c629 c270 c234 c206 c691 c22 c303 c162 c85 c696 c114 c155 c77 c48 c186 c51 c6 c219 c16 c604 c593 c566 c259 c266 c611 c573 c526 c536 c288 c296 c581 c491 c502 c512 c321 c340 c470 c432 c365
  have c698 := derive698 z c122 c159 c687 c171 c626 c629 c132 c22 c96
  have c699 := derive699 z c685 c173 c138 c101 c210 c692 c697 c194 c227 c698 c164 c131 c166 c204 c625 c236 c687 c269 c58 c126 c681 c91 c55 c114 c155 c26 c19 c48 c186 c610 c6 c219 c575 c604 c593 c566 c259 c263 c572 c526 c305 c299 c545 c534 c491 c342 c508 c467 c372 c441
  have c700 := derive700 z c470 c466 c503 c526 c497
  have c701 := derive701 z c575 c681 c119 c47 c11 c599 c606 c572 c533 c545 c512 c473 c700 c443 c406 c371 c306 c262 c266 c230 c226 c186
  have c702 := derive702 z c193 c240 c157 c138 c101 c128 c125 c171 c95 c204 c131 c63 c269 c91 c55 c26 c19 c610 c575 c701 c150 c120 c185 c78 c225 c229 c41 c254 c265 c12 c305 c299 c604 c594 c342 c570 c372 c405 c543 c539 c474 c512
  have c703 := derive703 z c138 c101 c157 c702 c687 c626 c629 c204 c22 c134 c57
  have c704 := derive704 z c173 c138 c210 c685 c699 c703 c158 c121 c691 c625 c203 c171 c132 c98 c58
  have c705 := derive705 z c135 c98 c58
  have c706 := derive706 z c541 c511 c534 c538 c505 c572 c525 c478 c471 c498 c458 c440 c405 c423 c434 c396 c402 c356 c375 c364 c321 c338 c297 c271
  have c707 := derive707 z c572 c536 c560 c593 c42 c11
  have c708 := derive708 z c304 c337 c409 c374 c404 c436 c469 c463 c492
  have c709 := derive709 z c158 c121 c566 c600 c42 c84 c708 c272 c228 c232 c196 c150 c192
  have c710 := derive710 z c158 c121 c209 c704 c626 c203 c705 c168 c95 c130 c235 c27 c61 c55 c89 c19 c607 c614 c580 c541 c706 c474 c509 c439 c707 c570 c499 c709 c565 c594 c47 c5
  have c711 := derive711 z c57 c95 c133
  have c712 := derive712 z c711 c98 c129 c92 c60
  have c713 := derive713 z c158 c121 c710 c625 c206 c712
  have c714 := derive714 z c204 c165
  have c715 := derive715 z c714 c202 c168
  have c716 := derive716 z c96 c60
  have c717 := derive717 z c716 c57 c94
  have c718 := derive718 z c157 c625 c715 c128 c86 c717
  have c719 := derive719 z c718 c626 c157 c86 c687 c201 c169 c130 c93 c61
  have c720 := derive720 z c91 c61
  have c721 := derive721 z c209 c713 c193 c157 c718 c626 c719 c128 c125 c95 c27 c720 c55 c62 c90 c19 c129 c78 c119 c607 c614 c205 c41 c150 c580 c541 c706 c235 c12 c185 c474 c509 c594 c225 c229 c570 c559 c254 c265 c500 c532 c299 c287 c308 c492 c334 c457 c364 c433
  have c722 := derive722 z c721 c122 c626 c209 c167 c126 c95 c236 c27 c720 c269 c55 c62 c90 c19 c129 c77 c113 c48 c607 c614 c205 c155 c6 c580 c541 c706 c200 c186 c593 c566 c474 c509 c231 c219 c526 c266 c491 c296 c329 c306 c467 c398 c338 c407
  have c723 := derive723 z c626 c721 c704 c722 c170 c705 c201
  have c724 := derive724 z c626 c170 c127 c201 c651 c132 c62
  have c725 := derive725 z c721 c626 c723 c724 c167 c687 c203 c163 c130 c86 c93 c61
  have c726 := derive726 z c625 c206 c130 c164 c59 c651
  have c727 := derive727 z c625 c234 c651 c49 c124 c162 c150 c120 c185 c78 c225 c41 c254 c15 c12 c299 c287 c607 c611 c594 c334 c327 c580 c559 c374 c364 c356 c542 c538 c406 c397 c389 c507 c472 c433
  have c728 := derive728 z c511 c541 c613 c578 c18 c14 c573 c53 c536 c6 c593 c566
  have c729 := derive729 z c726 c129 c97 c21 c167 c625 c204 c200 c209 c242 c234 c268 c274 c304 c337 c727 c728 c86 c160 c538 c578 c611 c541 c601 c16 c567 c505 c53 c48 c478 c11 c114 c440 c560 c156 c373 c531 c192 c226 c497 c260 c463 c300 c436 c363
  have c730 := derive730 z c537 c567
  have c731 := derive731 z c730 c602 c534 c51 c571 c565 c594 c5
  have c732 := derive732 z c726 c167 c625 c204 c200 c209 c242 c234 c268 c129 c97 c21 c274 c304 c337 c727 c728 c729 c731 c18 c14 c611 c53 c607 c542 c6 c573 c593 c526 c502 c475 c471 c437 c410
  have c733 := derive733 z c725 c625 c721 c167 c726 c204 c200 c234 c274 c209 c242 c304 c337 c268 c732 c509 c507 c542 c474 c611 c439 c409 c374 c369 c404 c334 c300 c321 c361 c390 c423 c435 c463 c500 c708 c525 c569
  have c734 := derive734 z c725 c625 c721 c209 c167 c242 c726 c204 c129 c200 c234 c97 c274 c268 c21 c304 c337 c727 c733 c576 c580 c613 c607 c14
  have c735 := derive735 z c725 c625 c721 c704 c734 c170 c717 c202 c59 c136
  have c736 := derive736 z c625 c170 c98 c202 c57 c136
  have c737 := derive737 z c677 c704 c180 c209 c144 c35 c721 c725 c625 c735 c122 c736 c167 c126 c95 c726 c242 c22 c204 c129 c609 c200 c234 c162 c91 c274 c268 c113 c149 c55 c304 c84 c42 c191 c337 c5 c16 c220 c600 c606 c253 c560 c525 c568 c579 c300 c542 c330 c363 c501 c410 c475
  have c738 := derive738 z c625 c245 c209 c32
  have c739 := derive739 z c625 c738 c248 c174 c215 c101 c669 c676 c670
  have c740 := derive740 z c739 c625 c248 c216 c33
  have c741 := derive741 z c739 c740 c704 c180
  have c742 := derive742 z c704 c180
  have c743 := derive743 z c741 c626 c742 c34 c216 c247
  have c744 := derive744 z c626 c34 c174 c215 c101 c669 c675 c674 c615 c201 c235 c271 c304 c671 c337 c673 c132 c94 c169 c724 c164 c25 c50 c19 c54 c90 c607 c681 c77 c41 c573 c580 c150 c12 c546 c197 c594 c507 c640 c559 c373 c538 c412 c500 c477
  have c745 := derive745 z c741 c626 c743 c744 c31 c209 c246
  have c746 := derive746 z c209 c35 c66 c721 c735 c139 c347 c551 c725 c122 c167 c126 c95 c726 c625 c242 c22 c204 c129 c609 c577 c200 c234 c162 c91 c542 c274 c268 c113 c149 c55 c337 c84 c42 c191 c16 c5 c220 c568 c600 c253 c560 c525 c300 c501 c330 c363 c475 c410
  have c747 := derive747 z c745 c737 c112 c746 c174 c215 c345 c30 c669 c103 c313 c517 c676 c670 c625 c271 c269 c201 c615 c673 c304 c132 c169 c724 c94 c337 c164 c25 c50 c19 c54 c90 c607 c681 c77 c41 c573 c580 c150 c12 c507 c197 c594 c640 c559 c373 c538 c412 c500 c477
  have c748 := derive748 z c737 c112 c75 c747 c742 c179 c216 c36 c284 c630
  have c749 := derive749 z c745 c748
  have c750 := derive750 z c749 c148 c111 c40 c216 c36 c284 c108 c630
  have c751 := derive751 z c749 c148 c111 c40 c750 c704 c210 c29 c71 c102
  have c752 := derive752 z c749 c148 c751 c746 c174 c215 c345 c30 c669 c676 c674 c670 c625 c271 c269 c201 c615 c304 c671 c337 c673 c169 c724 c94 c132 c25 c164 c50 c19 c54 c90 c607 c681 c77 c41 c573 c580 c150 c12 c546 c507 c197 c594 c640 c559 c373 c538 c412 c500 c477
  have c753 := derive753 z c739 c626 c744 c31 c209 c246
  have c754 := derive754 z c752 c753 c749 c148 c704 c210 c177 c383 c29 c102 c350 c142 c280 c338 c171 c276 c678
  have c755 := derive755 z c753 c754 c216 c740 c626 c34 c247
  have c756 := derive756 z c752 c755
  have c757 := derive757 z c33 c247 c626
  have c758 := derive758 z c757 c65 c213 c621 c676
  have c759 := derive759 z c756 c758 c30 c214 c622 c678 c629
  have c760 := derive760 z c756 c759 c704 c210 c742 c29 c183 c102 c68 c71 c280 c40 c316 c106 c276 c64 c625
  have c761 := derive761 z c32 c246 c626
  have c762 := derive762 z c760 c704 c209 c761 c66 c725 c721 c735 c625 c122 c736 c126 c95 c167 c726 c22 c242 c204 c129 c609 c200 c234 c162 c91 c274 c268 c113 c149 c55 c304 c84 c42 c191 c337 c16 c5 c220 c600 c606 c253 c560 c525 c579 c568 c300 c542 c330 c363 c501 c410 c475
  have c763 := derive763 z c762 c760 c174
  have c764 := derive764 z c763 c760 c345
  have c765 := derive765 z c756 c762 c760 c619 c669
  have c766 := derive766 z c765 c762 c760 c212
  have c769 := derive769 z c765 c760 c762 c620
  have c771 := derive771 z c766 c769 c764 c762 c676
  exact c771
