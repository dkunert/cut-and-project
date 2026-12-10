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
* `multiset_period_eq_one_of_eq` -- the boundary `N = D` of the degenerate case:
  `λ = N / D = 1` (Remarks `rem:boundary` and `rem:degenerate_small`).
* `cor_setlemultiset` -- Corollary `cor:setlemultiset`:
  `λ_set ∣ λ_multiset`, with equality if and only if `N ≤ D`.
* `set_period_eq_one_or_eq_multiset` -- from the proof of that corollary:
  `λ_set ∈ {1, λ_multiset}`.
* `cor_finite`, `cor_finite_set` -- Corollary `cor:finite`: the period length
  exists and is at most `N`.
* `cor_omega1`, `cor_small_omega`, `cor_medium_omega`, `cor_large_omega` --
  Corollaries `cor:omega1`, `cor:small_omega`, `cor:medium_omega` and
  `cor:large_omega`, which compare `λ_multiset` with `Λ = α + β + 1`.
* `levelNumber_lt_of_lt_one`, `cor_small_omega_eq` -- the proof of Corollary
  `cor:small_omega`: for `ω < 1` one has `N ≤ α + β − 1 < Λ` and `N < D`;
  hence, for `0 ≤ ω < 1`, `D ∤ N` and `λ = N < Λ`.
* `cor_medium_omega_sharp` -- the remark after Corollary `cor:medium_omega`:
  the example `(α, β, ω) = (2, 1, 3/2)` with `1 < ω < 2`, `N = D` and
  `λ = 1 < Λ`.
* `cor_large_omega_sharp` -- Remark `rem:degenerate_small`, after Corollary
  `cor:large_omega`: the example `(α, β, ω) = (2, 1, 3)` with `ω ≥ 2`,
  `N = 2 D` and `λ = 2 < Λ`.

The preamble of Section 7.1 says what these corollaries mean for `λ_set`.

* `isSetPeriodOf_iff_isMultisetPeriodOf` -- for `N ≤ D` the two period lengths
  are the same number, so every statement holds verbatim for `λ_set` (for
  Corollary `cor:finite` this is `cor_finite_set`).
* `set_period_eq_one_of_ge` -- for `N ≥ D`, in particular for `N > D`, the set
  period length is `1 < Λ`, so none of the conclusions `λ = Λ`, `λ ≥ Λ`,
  `λ > Λ` holds for `λ_set`.
* `levelNumber_le_of_lt_two`,
  `two_mul_add_two_mul_sub_one_le_sq_add_sq_iff`,
  `levelNumber_le_sq_add_sq_of_lt_two`, `levelNumber_slope_one` -- where the
  case `N > D` occurs: for `ω < 2` one has
  `N ≤ 2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`; this bound is at most `D`
  if and only if `(α, β) ≠ (1, 1)`, hence `N ≤ D` unless `α = β = 1`; and for
  `α = β = 1` one has `N = 2⌊ω⌋ + 1`, `D ∤ N`, and `N > D` exactly when
  `ω ≥ 1`.
* `cor_small_omega_set` -- Corollary `cor:small_omega` holds for `λ_set`
  without exception.
* `cor_omega1_set`, `cor_medium_omega_set_of_lt_two` -- Corollaries
  `cor:omega1` and `cor:medium_omega` hold for `λ_set` if `(α, β) ≠ (1, 1)`;
  `cor_omega1_set_fails`, `cor_medium_omega_set_fails` -- they fail for
  `α = β = 1`.
* `cor_medium_omega_set` -- Corollary `cor:medium_omega` for `λ_set` in the
  case `N ≤ D`, for all `ω ≥ 1`.
* `cor_large_omega_set` -- Corollary `cor:large_omega` holds for `λ_set` under
  the stronger hypothesis `N < D` in place of `D ∤ N`;
  `cor_large_omega_set_fails` -- it fails for `λ_set` at
  `(α, β, ω) = (3, 4, 4)`, where `D ∤ N` and `N > D`.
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

/-- A positive number `N` of levels forces `ω ≥ 0`: for `ω < 0` one has `⌊ωα⌋ ≤ 0` and
`⌊ωβ⌋ ≤ −1`, hence `⌊ωα⌋ + ⌊ωβ⌋ + 1 ≤ 0`. -/
private lemma nonneg_of_levelNumber_pos (α β : ℕ) (hβ : 0 < β) (ω : ℝ)
    (hN : 0 < (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) : 0 ≤ ω := by
  by_contra hneg
  have hω : ω < 0 := not_le.mp hneg
  have ha : ⌊ω * α⌋ < 1 := Int.floor_lt.mpr (by
    push_cast
    exact (mul_nonpos_of_nonpos_of_nonneg hω.le (Nat.cast_nonneg α)).trans_lt one_pos)
  have hb : ⌊ω * β⌋ < 0 := Int.floor_lt.mpr (by
    push_cast
    exact mul_neg_of_neg_of_pos hω (Nat.cast_pos.mpr hβ))
  omega

/-- The degenerate case at the boundary `N = D`: then `λ = N / D = 1` (Remark `rem:boundary`,
"The boundary case `N = D`, i.e. `N / D = 1`, gives `λ_multiset = 1`", and the last clause of
Remark `rem:degenerate_small`). -/
theorem multiset_period_eq_one_of_eq (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat = α ^ 2 + β ^ 2) :
    IsMultisetPeriodOf α β (acceptedPoints α β ω) 1 := by
  have hD : 0 < α ^ 2 + β ^ 2 := by have := pow_pos hβ 2; omega
  have h_ω := nonneg_of_levelNumber_pos α β hβ ω (hD.trans_eq hND.symm)
  have key := thm_degenerate α β h hβ ω h_ω (dvd_of_eq hND.symm)
  rwa [hND, Nat.div_self hD] at key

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
      have h2 : 1 < N / D := (Nat.lt_div_iff_mul_lt_of_dvd hD.ne' hd).mpr (by omega)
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

/-- **Proof of Corollary `cor:setlemultiset`** ("In every case
`λ_set ∈ {1, λ_multiset}`").  For `ω ≥ 0`, the set period length of the strip is `1` or the
multiset period length. -/
theorem set_period_eq_one_or_eq_multiset (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (Lm Ls : ℕ) (hm : IsMultisetPeriodOf α β (acceptedPoints α β ω) Lm)
    (hs : IsSetPeriodOf α β (acceptedPoints α β ω) Ls) : Ls = 1 ∨ Ls = Lm := by
  rcases Nat.lt_or_ge (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat (α ^ 2 + β ^ 2) with hlt | hge
  · exact Or.inr ((cor_setlemultiset α β h hβ ω h_ω Lm Ls hm hs).2.2.mpr hlt.le)
  · rw [isSetPeriodOf_iff α β h hβ ω h_ω, setPeriod, if_neg (not_lt.mpr hge)] at hs
    exact Or.inl hs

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

/-- For `ω = 1` the number of levels is `N = α + β + 1` (proof of Corollary `cor:omega1`). -/
private lemma levelNumber_one (α β : ℕ) :
    (⌊(1 : ℝ) * α⌋ + ⌊(1 : ℝ) * β⌋ + 1).toNat = α + β + 1 := by
  rw [one_mul, one_mul, Int.floor_natCast, Int.floor_natCast]
  omega

/-- **Corollary `cor:omega1`.**  For `ω = 1`, `λ = Λ = α + β + 1`. -/
theorem cor_omega1 (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) :
    IsMultisetPeriodOf α β (acceptedPoints α β 1) (α + β + 1) := by
  have hN := levelNumber_one α β
  have key := prop_generic_period α β h hβ 1 zero_le_one
    (by rw [hN]; exact not_sq_add_sq_dvd_add_add_one α β hα hβ)
  rwa [hN] at key

/-- **Proof of Corollary `cor:small_omega`** ("`⌊ωα⌋ ≤ α − 1` and `⌊ωβ⌋ ≤ β − 1`, so
`N ≤ α + β − 1 < Λ`.  Since `α + β − 1 < α² + β² = D` for all `α, β ≥ 1`, we have
`N < D`").  The hypothesis is `ω < 1`; no lower bound on `ω` is needed. -/
theorem levelNumber_lt_of_lt_one (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ) (h1 : ω < 1) :
    ⌊ω * α⌋ ≤ (α : ℤ) - 1 ∧ ⌊ω * β⌋ ≤ (β : ℤ) - 1 ∧
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α + β - 1 ∧ α + β - 1 < α + β + 1 ∧
      α + β - 1 < α ^ 2 + β ^ 2 ∧ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2 := by
  have ha : ⌊ω * α⌋ < (α : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hα) h1)
  have hb : ⌊ω * β⌋ < (β : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hβ) h1)
  have hα2 : α ≤ α ^ 2 := Nat.le_self_pow two_ne_zero α
  have hβ2 : β ≤ β ^ 2 := Nat.le_self_pow two_ne_zero β
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Corollary `cor:small_omega`.**  If `0 ≤ ω < 1`, then `λ < Λ`. -/
theorem cor_small_omega (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) (L : ℕ)
    (hL : IsMultisetPeriodOf α β (acceptedPoints α β ω) L) : L < α + β + 1 := by
  rw [isMultisetPeriodOf_iff α β h hβ ω h0] at hL
  subst hL
  have hle := multisetPeriod_le α β ω
  have hN := (levelNumber_lt_of_lt_one α β hα hβ ω h1).2.2.1
  omega

/-- **Proof of Corollary `cor:small_omega`, last step** ("we have `N < D`, hence `D ∤ N` and
`λ = N < Λ`").  For `0 ≤ ω < 1` the number `N` of levels is not a multiple of `D`, it is the
multiset period length, and it is less than `Λ = α + β + 1`. -/
theorem cor_small_omega_eq (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) :
    ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      IsMultisetPeriodOf α β (acceptedPoints α β ω) (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ∧
      (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α + β + 1 := by
  obtain ⟨-, -, hN, -, -, hND⟩ := levelNumber_lt_of_lt_one α β hα hβ ω h1
  have hnd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat :=
    Nat.not_dvd_of_pos_of_lt (N_pos_concrete α β ω h0) hND
  exact ⟨hnd, prop_generic_period α β h hβ ω h0 hnd, by omega⟩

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
For `(α, β, ω) = (2, 1, 3/2)` one has `1 < ω < 2` and `N = 5 = D`, so `D ∣ N`, and
`λ = N / D = 1`, which is less than `Λ = α + β + 1 = 4`. -/
theorem cor_medium_omega_sharp :
    (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
      (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 2 ^ 2 + 1 ^ 2 ∧
      IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 (3 / 2)) 1 ∧ 1 < 2 + 1 + 1 := by
  -- `N = ⌊3⌋ + ⌊3/2⌋ + 1 = 5 = D`
  have h3 : ⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have h1 : ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have hN : (⌊(3 / 2 : ℝ) * (2 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat =
      2 ^ 2 + 1 ^ 2 := by
    rw [h3, h1]; decide
  exact ⟨by norm_num, by norm_num, hN,
    multiset_period_eq_one_of_eq 2 1 (Nat.coprime_one_right 2) one_pos (3 / 2) hN, by decide⟩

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

/-- **Remark `rem:degenerate_small`.**  The condition `D ∤ N` in Corollary `cor:large_omega`
cannot be dropped either.  For the parameters `(α, β, ω) = (2, 1, 3)` of Example
`ex:degenerate` one has `ω ≥ 2` and `N = 10 = 2 D`, so `D ∣ N`, and `λ = N / D = 2`, which is
less than `Λ = α + β + 1 = 4`.  The case `D ∣ N` excluded in Corollaries `cor:medium_omega`
and `cor:large_omega` is the degenerate case of Theorem `thm:degenerate` (`thm_degenerate`),
which gives `λ = N / D`, in particular `λ = 1` for `N = D` (`multiset_period_eq_one_of_eq`). -/
theorem cor_large_omega_sharp :
    (2 : ℝ) ≤ 3 ∧
      (⌊(3 : ℝ) * (2 : ℕ)⌋ + ⌊(3 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 2 * (2 ^ 2 + 1 ^ 2) ∧
      IsMultisetPeriodOf 2 1 (acceptedPoints 2 1 3) 2 ∧ 2 < 2 + 1 + 1 := by
  -- `N = ⌊6⌋ + ⌊3⌋ + 1 = 10 = 2 D`
  have h6 : ⌊(3 : ℝ) * (2 : ℕ)⌋ = 6 := by rw [Int.floor_eq_iff]; norm_num
  have h3 : ⌊(3 : ℝ) * (1 : ℕ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have hN : (⌊(3 : ℝ) * (2 : ℕ)⌋ + ⌊(3 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 2 * (2 ^ 2 + 1 ^ 2) := by
    rw [h6, h3]; decide
  have key := thm_degenerate 2 1 (Nat.coprime_one_right 2) one_pos 3 (by norm_num)
    (Dvd.intro_left 2 hN.symm)
  rw [hN, Nat.mul_div_left 2 (by decide)] at key
  exact ⟨by norm_num, hN, key, by decide⟩

/-! ### Section 7.1, preamble: the corollaries for the set convention

"For `N ≤ D` one has `λ_set = λ_multiset`, so the statements below hold verbatim for `λ_set`.
For `N > D` one has `λ_set = 1 < Λ`, so the finiteness statement (Corollary `cor:finite`)
still holds, but the conclusions of Corollaries `cor:omega1`, `cor:medium_omega` and
`cor:large_omega` fail for `λ_set`.

For `ω < 2` one has `⌊ωα⌋ ≤ 2α − 1` and `⌊ωβ⌋ ≤ 2β − 1`, so
`N ≤ 2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`, which is at most `D` unless `α = β = 1`.
For `α = β = 1` one has `N = 2⌊ω⌋ + 1` and `D = 2`, so `D ∤ N`, and `N > D` exactly when
`ω ≥ 1`.  Hence Corollary `cor:small_omega` holds for `λ_set` without exception, and
Corollaries `cor:omega1` and `cor:medium_omega` hold for `λ_set` exactly when
`(α, β) ≠ (1, 1)`.  For `ω ≥ 2` both cases occur, `N < D` (Example `ex:set_lt`) and `N > D`
with `D ∤ N` (Example `ex:set_gt`), so Corollary `cor:large_omega` holds for `λ_set` only
under the stronger hypothesis `N < D` in place of `D ∤ N`." -/

/-- **Section 7.1, preamble, case `N ≤ D`** ("For `N ≤ D` one has `λ_set = λ_multiset`, so
the statements below hold verbatim for `λ_set`"), in general form: for `N ≤ D` a number is
the set period length if and only if it is the multiset period length.  Hence a statement about
`λ_multiset` at such parameters is the same statement about `λ_set`.  Both predicates are
not vacuous (`exists_strip_enumeration`, `exists_strip_set_enumeration`). -/
theorem isSetPeriodOf_iff_isMultisetPeriodOf (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β)
    (ω : ℝ) (h_ω : 0 ≤ ω) (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2) (L : ℕ) :
    IsSetPeriodOf α β (acceptedPoints α β ω) L ↔
      IsMultisetPeriodOf α β (acceptedPoints α β ω) L := by
  -- for `N ≤ D` the formulas `eq:setformula` and `eq:formula` give the same number
  have hformula := (setFormula_dvd_le_eq_multisetFormula (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat
    (α ^ 2 + β ^ 2) (N_pos_concrete α β ω h_ω) (by have := pow_pos hβ 2; omega)).2.2.mpr hND
  rw [isSetPeriodOf_iff α β h hβ ω h_ω, isMultisetPeriodOf_iff α β h hβ ω h_ω, setPeriod,
    multisetPeriod, hformula]

/-- **Section 7.1, preamble, case `N > D`** ("For `N > D` one has `λ_set = 1 < Λ`, so the
finiteness statement (Corollary `cor:finite`) still holds, but the conclusions of Corollaries
`cor:omega1`, `cor:medium_omega` and `cor:large_omega` fail for `λ_set`").  If `N ≥ D`, then
`λ_set = 1 < Λ`; the statement includes the boundary `N = D`.  Hence, wherever `N > D`, none
of the conclusions `λ = Λ` (Corollary `cor:omega1`), `λ ≥ Λ` (Corollary `cor:medium_omega`)
and `λ > Λ` (Corollary `cor:large_omega`) holds for `λ_set`.  The finiteness statement holds
in both conventions (`cor_finite_set`). -/
theorem set_period_eq_one_of_ge (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (hDN : α ^ 2 + β ^ 2 ≤ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : L = 1 ∧ L < α + β + 1 := by
  -- `N ≥ D > 0` forces `ω ≥ 0`
  have h_ω := nonneg_of_levelNumber_pos α β hβ ω (by have := pow_pos hβ 2; omega)
  rw [isSetPeriodOf_iff α β h hβ ω h_ω, setPeriod, if_neg (not_lt.mpr hDN)] at hL
  omega

/-- **Section 7.1, preamble** ("For `ω < 2` one has `⌊ωα⌋ ≤ 2α − 1` and `⌊ωβ⌋ ≤ 2β − 1`, so
`N ≤ 2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`"). -/
theorem levelNumber_le_of_lt_two (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ) (h2 : ω < 2) :
    ⌊ω * α⌋ ≤ 2 * (α : ℤ) - 1 ∧ ⌊ω * β⌋ ≤ 2 * (β : ℤ) - 1 ∧
      ((⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat : ℤ) ≤ 2 * α + 2 * β - 1 ∧
      (2 * α + 2 * β - 1 : ℤ) =
        ((α ^ 2 + β ^ 2 : ℕ) : ℤ) + 1 - ((α : ℤ) - 1) ^ 2 - ((β : ℤ) - 1) ^ 2 := by
  have ha : ⌊ω * α⌋ < 2 * (α : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_mul_of_pos_right h2 (Nat.cast_pos.mpr hα))
  have hb : ⌊ω * β⌋ < 2 * (β : ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact mul_lt_mul_of_pos_right h2 (Nat.cast_pos.mpr hβ))
  refine ⟨by omega, by omega, by omega, ?_⟩
  push_cast
  ring

/-- **Section 7.1, preamble** ("which is at most `D` unless `α = β = 1`").  The bound
`2α + 2β − 1` of `levelNumber_le_of_lt_two` is at most `D` if and only if
`(α, β) ≠ (1, 1)`; this holds for all natural numbers `α` and `β`. -/
theorem two_mul_add_two_mul_sub_one_le_sq_add_sq_iff (α β : ℕ) :
    2 * (α : ℤ) + 2 * β - 1 ≤ ((α ^ 2 + β ^ 2 : ℕ) : ℤ) ↔ ¬ (α = 1 ∧ β = 1) := by
  constructor
  · rintro hle ⟨rfl, rfl⟩
    norm_num at hle
  · intro hne
    -- `(α − 1)² + (β − 1)² ≥ 1`, because `α ≠ 1` or `β ≠ 1`
    have hsq : 1 ≤ ((α : ℤ) - 1) ^ 2 + ((β : ℤ) - 1) ^ 2 := by
      rcases eq_or_ne α 1 with rfl | h1
      · have hβ : (β : ℤ) - 1 ≠ 0 := by omega
        exact le_add_of_nonneg_of_le (sq_nonneg _)
          ((one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hβ))
      · have hα : (α : ℤ) - 1 ≠ 0 := by omega
        exact le_add_of_le_of_nonneg ((one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hα))
          (sq_nonneg _)
    -- `2α + 2β − 1 = D + 1 − (α − 1)² − (β − 1)²`
    have hD : (2 * α + 2 * β - 1 : ℤ) =
        ((α ^ 2 + β ^ 2 : ℕ) : ℤ) + 1 - ((α : ℤ) - 1) ^ 2 - ((β : ℤ) - 1) ^ 2 := by
      push_cast
      ring
    linarith

/-- **Section 7.1, preamble.**  Hence, for `ω < 2` and `(α, β) ≠ (1, 1)`, one has
`N ≤ D`. -/
theorem levelNumber_le_sq_add_sq_of_lt_two (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) (ω : ℝ) (h2 : ω < 2) :
    (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat ≤ α ^ 2 + β ^ 2 := by
  have hN := (levelNumber_le_of_lt_two α β hα hβ ω h2).2.2.1
  have hD := (two_mul_add_two_mul_sub_one_le_sq_add_sq_iff α β).mpr hne
  exact_mod_cast hN.trans hD

/-- **Section 7.1, preamble** ("For `α = β = 1` one has `N = 2⌊ω⌋ + 1` and `D = 2`, so
`D ∤ N`, and `N > D` exactly when `ω ≥ 1`"). -/
theorem levelNumber_slope_one (ω : ℝ) (h_ω : 0 ≤ ω) :
    ((⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat : ℤ) = 2 * ⌊ω⌋ + 1 ∧
      ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat ∧
      (1 ^ 2 + 1 ^ 2 < (⌊ω * (1 : ℕ)⌋ + ⌊ω * (1 : ℕ)⌋ + 1).toNat ↔ 1 ≤ ω) := by
  have h0 : 0 ≤ ⌊ω⌋ := Int.floor_nonneg.mpr h_ω
  have hD : 1 ^ 2 + 1 ^ 2 = 2 := by norm_num
  rw [Nat.cast_one, mul_one, hD, ← Int.floor_pos (a := ω)]
  omega

/-- **Corollary `cor:small_omega` for the set convention** (Section 7.1, preamble:
"Corollary `cor:small_omega` holds for `λ_set` without exception").  If `0 ≤ ω < 1`, then
`λ_set < Λ`.  The condition `N ≤ D` is not a hypothesis: `N < D` holds for all `0 ≤ ω < 1`
(`levelNumber_lt_of_lt_one`, from the proof of Corollary `cor:small_omega`). -/
theorem cor_small_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β) (ω : ℝ)
    (h0 : 0 ≤ ω) (h1 : ω < 1) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : L < α + β + 1 := by
  rw [isSetPeriodOf_iff α β h hβ ω h0] at hL
  subst hL
  have hle := setPeriod_le α β ω h0
  have hN := (levelNumber_lt_of_lt_one α β hα hβ ω h1).2.2.1
  omega

/-- **Corollary `cor:omega1` for the set convention** (Section 7.1, preamble: "Corollaries
`cor:omega1` and `cor:medium_omega` hold for `λ_set` exactly when `(α, β) ≠ (1, 1)`").  For
`ω = 1` and `(α, β) ≠ (1, 1)`, `λ_set = Λ = α + β + 1`.  For `α = β = 1` the statement fails
(`cor_omega1_set_fails`). -/
theorem cor_omega1_set (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α) (hβ : 0 < β)
    (hne : ¬ (α = 1 ∧ β = 1)) :
    IsSetPeriodOf α β (acceptedPoints α β 1) (α + β + 1) :=
  -- `N ≤ D`, so Corollary `cor:omega1` holds verbatim
  (isSetPeriodOf_iff_isMultisetPeriodOf α β h hβ 1 zero_le_one
    (levelNumber_le_sq_add_sq_of_lt_two α β hα hβ hne 1 one_lt_two) _).mpr
    (cor_omega1 α β h hα hβ)

/-- **Section 7.1, preamble: Corollary `cor:omega1` fails for `λ_set` if `α = β = 1`.**
For `α = β = 1` and `ω = 1` one has `N = 3 > D = 2`, so `λ_set = 1`, and `λ_set` is not
`Λ = 3` (whereas `λ_multiset = 3` by `cor_omega1`). -/
theorem cor_omega1_set_fails :
    IsSetPeriodOf 1 1 (acceptedPoints 1 1 1) 1 ∧
      ¬ IsSetPeriodOf 1 1 (acceptedPoints 1 1 1) (1 + 1 + 1) := by
  -- `N = 1 + 1 + 1 = 3`
  have hiff := isSetPeriodOf_iff 1 1 (Nat.coprime_one_right 1) one_pos 1 zero_le_one
  have hset : setPeriod 1 1 1 = 1 := by
    rw [setPeriod, levelNumber_one]
    decide
  rw [hiff, hiff, hset]
  decide

/-- **Corollary `cor:medium_omega` for the set convention, case `N ≤ D`** (Section 7.1,
preamble: "the statements below hold verbatim for `λ_set`").  If `1 ≤ ω` and `N < D`, then
`λ_set ≥ Λ`.  The hypothesis `N < D` says `N ≤ D` and `D ∤ N`; as in `cor_medium_omega`,
the upper bound `ω < 2` is not needed. -/
theorem cor_medium_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h1 : 1 ≤ ω)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L := by
  have h_ω : 0 ≤ ω := zero_le_one.trans h1
  exact cor_medium_omega α β h hβ ω h1
    (Nat.not_dvd_of_pos_of_lt (N_pos_concrete α β ω h_ω) hND) L
    ((isSetPeriodOf_iff_isMultisetPeriodOf α β h hβ ω h_ω hND.le L).mp hL)

/-- **Corollary `cor:medium_omega` for the set convention, for `ω < 2`** (Section 7.1,
preamble: "Corollaries `cor:omega1` and `cor:medium_omega` hold for `λ_set` exactly when
`(α, β) ≠ (1, 1)`").  If `1 ≤ ω < 2`, `(α, β) ≠ (1, 1)` and `D ∤ N`, then `λ_set ≥ Λ`.  For
`α = β = 1` the statement fails (`cor_medium_omega_set_fails`).  (The paper states Corollary
`cor:medium_omega` for `1 < ω < 2`; the strictness of the lower bound is not needed.) -/
theorem cor_medium_omega_set_of_lt_two (α β : ℕ) (h : Nat.Coprime α β) (hα : 0 < α)
    (hβ : 0 < β) (hne : ¬ (α = 1 ∧ β = 1)) (ω : ℝ) (h1 : 1 ≤ ω) (h2 : ω < 2)
    (hdvd : ¬ (α ^ 2 + β ^ 2) ∣ (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 ≤ L :=
  -- `N ≤ D`, so Corollary `cor:medium_omega` holds verbatim
  cor_medium_omega α β h hβ ω h1 hdvd L
    ((isSetPeriodOf_iff_isMultisetPeriodOf α β h hβ ω (zero_le_one.trans h1)
      (levelNumber_le_sq_add_sq_of_lt_two α β hα hβ hne ω h2) L).mp hL)

/-- **Section 7.1, preamble: Corollary `cor:medium_omega` fails for `λ_set` if
`α = β = 1`.**  For `α = β = 1` and `ω = 3/2` one has `1 < ω < 2`, `N = 3` and `D = 2`, so
`D ∤ N`; but `N > D` and `λ_set = 1 < 3 = Λ` (whereas `λ_multiset = 3 ≥ Λ` by
`cor_medium_omega`). -/
theorem cor_medium_omega_set_fails :
    ¬ (1 ^ 2 + 1 ^ 2) ∣ (⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat ∧
      IsSetPeriodOf 1 1 (acceptedPoints 1 1 (3 / 2)) 1 := by
  -- `N = ⌊3/2⌋ + ⌊3/2⌋ + 1 = 3`
  have h1 : ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have hN : (⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + ⌊(3 / 2 : ℝ) * (1 : ℕ)⌋ + 1).toNat = 3 := by
    rw [h1]; decide
  constructor
  · rw [hN]; decide
  · rw [isSetPeriodOf_iff 1 1 (Nat.coprime_one_right 1) one_pos (3 / 2) (by norm_num),
      setPeriod, hN]
    decide

/-- **Corollary `cor:large_omega` for the set convention** (Section 7.1, preamble:
"Corollary `cor:large_omega` holds for `λ_set` only under the stronger hypothesis `N < D` in
place of `D ∤ N`").  If `ω ≥ 2` and `N < D`, then `λ_set > Λ`.  The hypothesis `D ∤ N` of
the corollary follows from `N < D`; without `N < D` the statement fails
(`cor_large_omega_set_fails`). -/
theorem cor_large_omega_set (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ) (h2 : 2 ≤ ω)
    (hND : (⌊ω * α⌋ + ⌊ω * β⌋ + 1).toNat < α ^ 2 + β ^ 2) (L : ℕ)
    (hL : IsSetPeriodOf α β (acceptedPoints α β ω) L) : α + β + 1 < L := by
  have h_ω : 0 ≤ ω := zero_le_two.trans h2
  exact cor_large_omega α β h hβ ω h2
    (Nat.not_dvd_of_pos_of_lt (N_pos_concrete α β ω h_ω) hND) L
    ((isSetPeriodOf_iff_isMultisetPeriodOf α β h hβ ω h_ω hND.le L).mp hL)

/-- **Section 7.1, preamble: Corollary `cor:large_omega` fails for `λ_set` without
`N < D`.**  For `(α, β, ω) = (3, 4, 4)`, the parameters of Example `ex:set_gt`, one has
`ω ≥ 2`, `N = 29` and `D = 25`, so `D ∤ N`; but `N > D` and `λ_set = 1 < 8 = Λ` (whereas
`λ_multiset = 29 > Λ` by `cor_large_omega`). -/
theorem cor_large_omega_set_fails :
    ¬ (3 ^ 2 + 4 ^ 2) ∣ (⌊(4 : ℝ) * (3 : ℕ)⌋ + ⌊(4 : ℝ) * (4 : ℕ)⌋ + 1).toNat ∧
      IsSetPeriodOf 3 4 (acceptedPoints 3 4 4) 1 := by
  -- `N = ⌊12⌋ + ⌊16⌋ + 1 = 29`
  have h12 : ⌊(4 : ℝ) * (3 : ℕ)⌋ = 12 := by rw [Int.floor_eq_iff]; norm_num
  have h16 : ⌊(4 : ℝ) * (4 : ℕ)⌋ = 16 := by rw [Int.floor_eq_iff]; norm_num
  have hN : (⌊(4 : ℝ) * (3 : ℕ)⌋ + ⌊(4 : ℝ) * (4 : ℕ)⌋ + 1).toNat = 29 := by
    rw [h12, h16]; decide
  constructor
  · rw [hN]; decide
  · rw [isSetPeriodOf_iff 3 4 (by decide) (by norm_num) 4 (by norm_num), setPeriod, hN]
    decide

end Corollaries

end CutAndProject
