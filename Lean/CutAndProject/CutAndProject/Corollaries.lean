import CutAndProject.Periods

/-!
# The period lengths as predicates, Corollary 6.2 and Section 7.1

`Strip.lean` proves the two period theorems for every enumeration of the strip.
This file turns them into statements about the period lengths `λ_multiset` and
`λ_set` themselves and derives the corollaries of the paper that only compare
the two formulas.  Throughout, `N = ⌊ωα⌋ + ⌊ωβ⌋ + 1` and `D = α² + β²`.

* `IsMultisetPeriodOf`, `IsSetPeriodOf` -- "`L` is the multiset (set) period
  length of a set `S` of lattice points": the gap sequence of every admissible
  enumeration of `S` has minimal period `L`.  For a set without admissible
  enumeration both predicates hold for every `L`; they say something only
  together with an existence theorem for the enumeration.
* `multisetPeriod`, `setPeriod` -- the right-hand sides of the formulas
  `eq:formula` and `eq:setformula`.
* `isMultisetPeriodOf_iff`, `isSetPeriodOf_iff` -- Theorems `thm:main` and
  `thm:setperiod` in this language: for the strip, `L` is the period length if
  and only if it is the value of the formula.  The enumerations exist
  (`exists_strip_enumeration`, `exists_strip_set_enumeration`), so the period
  length is unique.
* `prop_generic_period`, `thm_degenerate` -- Proposition `prop:generic_period`
  (`D ∤ N`) and Theorem `thm:degenerate` (`D ∣ N`), the two cases of `thm:main`.
* `cor_setlemultiset` -- Corollary `cor:setlemultiset`:
  `λ_set ∣ λ_multiset`, with equality if and only if `N ≤ D`.
* `cor_finite`, `cor_finite_set` -- Corollary `cor:finite`: the period length
  exists and is at most `N`.
* `cor_omega1`, `cor_small_omega`, `cor_medium_omega`, `cor_large_omega` --
  Corollaries `cor:omega1`, `cor:small_omega`, `cor:medium_omega` and
  `cor:large_omega`, which compare `λ_multiset` with `Λ = α + β + 1`.
* `cor_medium_omega_sharp` -- the remark after Corollary `cor:medium_omega`:
  the example `(α, β, ω) = (2, 1, 3/2)` with `D ∣ N` and `λ = 1 < Λ`.
-/

namespace CutAndProject

section Corollaries

/-- `L` is the multiset period length `λ_multiset` of the set `S` of lattice points: the
minimal period of the gap sequence of every nondecreasing enumeration of `S`.  If `S` has no
such enumeration (for example `S = ∅`), the predicate holds for every `L`, so it says
something only together with an existence theorem for the enumeration:
`exists_strip_enumeration` for the strip, `exists_levels_enumeration` (`Levels.lean`) and
`exists_shifted_enumeration` (`Shifted.lean`). -/
def IsMultisetPeriodOf (α β : ℕ) (S : Set (ℤ × ℤ)) (L : ℕ) : Prop :=
  ∀ e : ℤ ≃ {z : ℤ × ℤ // z ∈ S}, Monotone (fun i => ptilde α β (e i)) →
    HasPeriodLength (fun i => ptilde α β (e (i + 1)) - ptilde α β (e i)) L

/-- `L` is the set period length `λ_set` of `S`: the minimal period of the gap sequence of
every increasing enumeration of the set of projected values of `S`.  If this set has no such
enumeration (for example `S = ∅`), the predicate holds for every `L`, so it says something
only together with an existence theorem for the enumeration:
`exists_strip_set_enumeration` for the strip, `exists_levels_set_enumeration` (`Levels.lean`)
and `exists_shifted_set_enumeration` (`Shifted.lean`). -/
def IsSetPeriodOf (α β : ℕ) (S : Set (ℤ × ℤ)) (L : ℕ) : Prop :=
  ∀ s : ℤ → ℤ, StrictMono s → Set.range s = ptilde α β '' S →
    HasPeriodLength (fun i => s (i + 1) - s i) L

/-- The right-hand side of formula `eq:formula`. -/
noncomputable def multisetPeriod (α β : ℕ) (ω : ℝ) : ℕ :=
  if (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat then
    (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)
  else (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat

/-- The right-hand side of formula `eq:setformula`. -/
noncomputable def setPeriod (α β : ℕ) (ω : ℝ) : ℕ :=
  if (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2 then (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat else 1

/-- Theorem `thm:main`: `λ_multiset` exists, is unique, and is given by `eq:formula`. -/
theorem isMultisetPeriodOf_iff (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (L : ℕ) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) L ↔ L = multisetPeriod α β ω := by
  constructor
  · -- an enumeration exists; its gap sequence has only one period length
    intro hL
    obtain ⟨e, he⟩ := exists_strip_enumeration α β h hβ ω h_ω
    exact hasPeriodLength_unique (hL e he) (main_theorem_strip α β h hβ ω h_ω e he)
  · rintro rfl e he
    exact main_theorem_strip α β h hβ ω h_ω e he

/-- Theorem `thm:setperiod`: `λ_set` exists, is unique, and is given by `eq:setformula`. -/
theorem isSetPeriodOf_iff (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (L : ℕ) :
    IsSetPeriodOf α β (acceptedPoints α β ω) L ↔ L = setPeriod α β ω := by
  constructor
  · intro hL
    obtain ⟨s, hs, hrange⟩ := exists_strip_set_enumeration α β h hβ ω h_ω
    exact hasPeriodLength_unique (hL s hs hrange)
      (set_main_theorem_strip α β h hβ ω h_ω s hs hrange)
  · rintro rfl s hs hrange
    exact set_main_theorem_strip α β h hβ ω h_ω s hs hrange

/-- **Proposition `prop:generic_period`.** -/
theorem prop_generic_period (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := by
  rw [isMultisetPeriodOf_iff α β h hβ ω h_ω, multisetPeriod, if_neg hdvd]

/-- **Theorem `thm:degenerate`.** -/
theorem thm_degenerate (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (hdvd : (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω)
      ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat / (α ^ 2 + β ^ 2)) := by
  rw [isMultisetPeriodOf_iff α β h hβ ω h_ω, multisetPeriod, if_pos hdvd]

/-- The comparison of the formulas `eq:setformula` and `eq:formula` on the three regimes
`N < D`, `N = D`, `N > D` (proof of Corollary `cor:setlemultiset`). -/
private lemma setFormula_dvd_le_eq_multisetFormula (N D : ℕ) (hN : 0 < N) (hD : 0 < D) :
    (if N < D then N else 1) ∣ (if D ∣ N then N / D else N) ∧
      (if N < D then N else 1) ≤ (if D ∣ N then N / D else N) ∧
      ((if N < D then N else 1) = (if D ∣ N then N / D else N) ↔ N ≤ D) := by
  rcases lt_trichotomy N D with hlt | rfl | hgt
  · -- `N < D`: then `D ∤ N`, and both formulas give `N`
    rw [if_pos hlt, if_neg (Nat.not_dvd_of_pos_of_lt hN hlt)]
    exact ⟨dvd_rfl, le_rfl, iff_of_true rfl hlt.le⟩
  · -- `N = D`: both formulas give `1`
    rw [if_neg (lt_irrefl N), if_pos dvd_rfl, Nat.div_self hN]
    exact ⟨dvd_rfl, le_rfl, iff_of_true rfl le_rfl⟩
  · -- `N > D`: the set formula gives `1`, the multiset formula at least `2`
    rw [if_neg (not_lt.mpr hgt.le)]
    by_cases hd : D ∣ N
    · rw [if_pos hd]
      have h2 : 2 ≤ N / D := by
        obtain ⟨k, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left k hD]
        by_contra hk
        have hk1 : k ≤ 1 := by omega
        have := Nat.mul_le_mul_left D hk1
        omega
      exact ⟨one_dvd _, by omega, iff_of_false (by omega) (by omega)⟩
    · rw [if_neg hd]
      exact ⟨one_dvd _, by omega, iff_of_false (by omega) (by omega)⟩

/-- **Corollary `cor:setlemultiset`.**  `λ_set ∣ λ_multiset`, `λ_set ≤ λ_multiset`, with
equality if and only if `N ≤ D`. -/
theorem cor_setlemultiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω)
    (Lm Ls : ℕ) (hm : IsMultisetPeriodOf α β (acceptedPoints α β ω) Lm)
    (hs : IsSetPeriodOf α β (acceptedPoints α β ω) Ls) :
    Ls ∣ Lm ∧ Ls ≤ Lm ∧ (Ls = Lm ↔ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2) := by
  rw [isMultisetPeriodOf_iff α β h hβ ω h_ω] at hm
  rw [isSetPeriodOf_iff α β h hβ ω h_ω] at hs
  subst hm hs
  exact setFormula_dvd_le_eq_multisetFormula _ _ (N_pos_concrete α β ω h_ω)
    (by have := pow_pos hβ 2; omega)

/-- Formula `eq:formula` gives at most `N`. -/
private lemma multisetPeriod_le (α β : ℕ) (ω : ℝ) :
    multisetPeriod α β ω ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := by
  unfold multisetPeriod
  split_ifs
  · exact Nat.div_le_self _ _
  · exact le_rfl

/-- Formula `eq:setformula` gives at most `N`. -/
private lemma setPeriod_le (α β : ℕ) (ω : ℝ) (h_ω : 0 ≤ ω) :
    setPeriod α β ω ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat := by
  unfold setPeriod
  split_ifs
  · exact le_rfl
  · exact N_pos_concrete α β ω h_ω

/-- **Corollary `cor:finite`.**  The multiset period length is finite, and at most `N`. -/
theorem cor_finite (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω) :
    ∃ L : ℕ, L ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsMultisetPeriodOf α β (acceptedPoints α β ω) L :=
  ⟨multisetPeriod α β ω, multisetPeriod_le α β ω,
    (isMultisetPeriodOf_iff α β h hβ ω h_ω _).mpr rfl⟩

/-- Corollary `cor:finite` for the set convention. -/
theorem cor_finite_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h_ω : 0 ≤ ω) :
    ∃ L : ℕ, L ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsSetPeriodOf α β (acceptedPoints α β ω) L :=
  ⟨setPeriod α β ω, setPeriod_le α β ω h_ω, (isSetPeriodOf_iff α β h hβ ω h_ω _).mpr rfl⟩

/-- `Λ = α + β + 1` is not divisible by `D = α² + β²`: for `(α, β) ≠ (1, 1)` because
`Λ < D`, and for `(α, β) = (1, 1)` because `2 ∤ 3` (proof of Corollary `cor:omega1`). -/
private lemma not_sq_add_sq_dvd_add_add_one (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ¬ (α ^ 2 + β ^ 2) ∣ (α + β + 1) := by
  have hα2 : α ≤ α ^ 2 := Nat.le_self_pow two_ne_zero α
  have hβ2 : β ≤ β ^ 2 := Nat.le_self_pow two_ne_zero β
  by_cases h11 : α = 1 ∧ β = 1
  · obtain ⟨rfl, rfl⟩ := h11
    decide
  · apply Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
    rcases Nat.lt_or_ge 1 α with h2 | h2
    · have : 2 * α ≤ α ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right α h2
      omega
    · have h2' : 1 < β := by omega
      have : 2 * β ≤ β ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right β h2'
      omega

/-- **Corollary `cor:omega1`.**  For `ω = 1`, `λ = Λ = α + β + 1`. -/
theorem cor_omega1 (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) :
    IsMultisetPeriodOf α β (acceptedPoints α β 1) (α + β + 1) := by
  have hN : (⌊(1 : ℝ) * α⌋ + ⌊(1 : ℝ) * β⌋ + 1).toNat = α + β + 1 := by
    rw [one_mul, one_mul, Int.floor_natCast, Int.floor_natCast]
    omega
  have key := prop_generic_period α β h hβ 1 zero_le_one
    (by rw [hN]; exact not_sq_add_sq_dvd_add_add_one α β hα hβ)
  rwa [hN] at key

/-- **Corollary `cor:small_omega`.**  If `0 < ω < 1`, then `λ < Λ`. -/
theorem cor_small_omega (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 < ω) (h1 : ω < 1) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : L < α + β + 1 := by
  rw [isMultisetPeriodOf_iff α β h hβ ω h0.le] at hL
  subst hL
  have hle := multisetPeriod_le α β ω
  -- `⌊ωα⌋ ≤ α − 1` and `⌊ωβ⌋ ≤ β − 1`
  have ha : ⌊ω * α⌋ < (α : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hα) h1)
  have hb : ⌊ω * β⌋ < (β : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hβ) h1)
  omega

/-- **Corollary `cor:medium_omega`.**  If `1 ≤ ω` and `D ∤ N`, then `λ ≥ Λ`.  (The paper
states this for `1 < ω < 2`; neither the strictness nor the upper bound is needed.) -/
theorem cor_medium_omega (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h1 : 1 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L := by
  rw [isMultisetPeriodOf_iff α β h hβ ω (zero_le_one.trans h1), multisetPeriod,
    if_neg hdvd] at hL
  subst hL
  -- `⌊ωα⌋ ≥ α` and `⌊ωβ⌋ ≥ β`
  have ha : (α : ℤ) ≤ ⌊ω * α⌋ :=
    Int.le_floor.mpr (by push_cast; exact le_mul_of_one_le_left (Nat.cast_nonneg α) h1)
  have hb : (β : ℤ) ≤ ⌊ω * β⌋ :=
    Int.le_floor.mpr (by push_cast; exact le_mul_of_one_le_left (Nat.cast_nonneg β) h1)
  omega

/-- The remark after Corollary `cor:medium_omega`: the condition `D ∤ N` cannot be dropped.
For `(α, β, ω) = (2, 1, 3/2)` one has `D ∣ N` and `λ = 1 < 4 = Λ`. -/
theorem cor_medium_omega_sharp :
    IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 ∧
      (2 ^ 2 + 1 ^ 2) ∣ (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat := by
  -- `N = ⌊3⌋ + ⌊3/2⌋ + 1 = 5 = D`
  have h3 : ⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have h1 : ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have hN : (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 5 := by
    rw [h3, h1]; rfl
  have hdvd : (2 ^ 2 + 1 ^ 2) ∣
      (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat := by
    rw [hN]; decide
  have key := thm_degenerate 2 1 (Nat.coprime_one_right 2) one_pos (3 / 2) (by norm_num) hdvd
  rw [hN] at key
  exact ⟨key, hdvd⟩

/-- **Corollary `cor:large_omega`.**  If `ω ≥ 2` and `D ∤ N`, then `λ > Λ`. -/
theorem cor_large_omega (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h2 : 2 ≤ ω)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 < L := by
  rw [isMultisetPeriodOf_iff α β h hβ ω (zero_le_two.trans h2), multisetPeriod,
    if_neg hdvd] at hL
  subst hL
  -- `⌊ωα⌋ ≥ 2α` and `⌊ωβ⌋ ≥ 2β`
  have ha : (2 * α : ℤ) ≤ ⌊ω * α⌋ :=
    Int.le_floor.mpr (by push_cast; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg α))
  have hb : (2 * β : ℤ) ≤ ⌊ω * β⌋ :=
    Int.le_floor.mpr (by push_cast; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg β))
  omega

end Corollaries

end CutAndProject
