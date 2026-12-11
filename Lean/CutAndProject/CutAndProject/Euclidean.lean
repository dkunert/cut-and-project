import CutAndProject.Corollaries

/-!
# Orthogonal projection and the Euclidean gap sequence

Sections 2.2 and 2.4 of the paper: the accepted lattice points are projected
orthogonally onto the line `f(x) = (α/β) x`, and the gap sequence consists of the
Euclidean distances between consecutive projected points.  This file shows that
this sequence is the integer gap sequence of `Strip.lean`, divided by `√D` with
`D = α² + β²`, so both period theorems hold for it unchanged.

* `toPlane`, `orthProj`, `euclidDist` -- a lattice point as a point of the plane,
  the projection matrix of Section 2.2 and the Euclidean distance.  Mathlib's own
  distance on `ℝ × ℝ` is the maximum metric; `euclidDist_eq_dist` identifies
  `euclidDist` with the distance of `EuclideanSpace ℝ (Fin 2)`.
* `orthProj_on_line`, `orthProj_residual_orthogonal`,
  `eq_orthProj_of_on_line_of_orthogonal` -- `orthProj` is the orthogonal projection
  onto `f`: the only point of the line whose residual is orthogonal to the line.
* `orthProj_fst` -- Section 2.2: the first coordinate of the projection of a point
  `(x, y)` of the plane is the paper's `p_x = β (βx + αy) / (α² + β²)`.
* `orthProj_toPlane_fst`, `orthProj_toPlane` -- Section 2.2: the projection of a
  lattice point is `(p̃ / D) · (β, α)` with `p̃ = βx + αy`; its first coordinate is
  `β p̃ / D`.
* `euclidDist_direction_sq` -- Remark `rem:D`: `D` is the squared length of the
  direction vector `(β, α)`.
* `euclidDist_orthProj` -- Section 2.4 and Remark `rem:gapvalues`:
  the Euclidean distance between two projected lattice points is the absolute
  difference of their values `p̃`, divided by `√D`.
* `monotone_orthProj_fst_iff` -- Section 2.2: the order along the line is the order
  of `p̃`.
* `intCast_div_injective` -- dividing by a nonzero constant is injective on the
  integers, so the passage from integer gaps to Euclidean gaps keeps the periods.
* `main_theorem_euclidean`, `set_main_theorem_euclidean` -- Theorems `thm:main` and
  `thm:setperiod` for the Euclidean gap sequence.
* `exists_euclidean_enumeration`, `exists_euclidean_set_enumeration` -- the
  enumerations of these two theorems exist.

The order along the line `f` is the order of the first coordinate: `β > 0`, so the
line is not vertical.
-/

namespace CutAndProject

section Euclidean

/-- A lattice point as a point of the plane. -/
def toPlane (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- The orthogonal projection onto the line `f(x) = (α/β) x`: the matrix formula of
Section 2.2 of the paper. -/
noncomputable def orthProj (α β : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (((β : ℝ) ^ 2 * v.1 + (α : ℝ) * (β : ℝ) * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2),
   ((α : ℝ) * (β : ℝ) * v.1 + (α : ℝ) ^ 2 * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2))

/-- The Euclidean distance in the plane. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- `D = α² + β²` is positive, as a real number. -/
private lemma sq_add_sq_pos (α β : ℕ) (hβ : 0 < β) : (0 : ℝ) < (α : ℝ) ^ 2 + (β : ℝ) ^ 2 := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  positivity

/-- `euclidDist` is the distance of Mathlib's Euclidean plane. -/
lemma euclidDist_eq_dist (p q : ℝ × ℝ) :
    euclidDist p q = dist (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) !₂[q.1, q.2] := by
  rw [euclidDist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- The projected point lies on the line `f`. -/
lemma orthProj_on_line (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    (orthProj α β v).2 = (α : ℝ) / (β : ℝ) * (orthProj α β v).1 := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hD := sq_add_sq_pos α β hβ
  simp only [orthProj]
  field_simp

/-- The residual `v − orthProj v` is orthogonal to the direction `(β, α)` of `f`. -/
lemma orthProj_residual_orthogonal (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    (v.1 - (orthProj α β v).1) * (β : ℝ) + (v.2 - (orthProj α β v).2) * (α : ℝ) = 0 := by
  have hD := sq_add_sq_pos α β hβ
  simp only [orthProj]
  field_simp
  ring

/-- `orthProj` is the orthogonal projection: it is the only point of the line `f` whose
residual is orthogonal to `f`. -/
lemma eq_orthProj_of_on_line_of_orthogonal (α β : ℕ) (hβ : 0 < β) (v w : ℝ × ℝ)
    (hw : w.2 = (α : ℝ) / (β : ℝ) * w.1)
    (horth : (v.1 - w.1) * (β : ℝ) + (v.2 - w.2) * (α : ℝ) = 0) : w = orthProj α β v := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hD := sq_add_sq_pos α β hβ
  -- the two conditions give `w.1 = β (β v.1 + α v.2) / D`, and `w.2` follows from the line
  have h1 : w.1 = ((β : ℝ) ^ 2 * v.1 + (α : ℝ) * (β : ℝ) * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
    rw [hw] at horth
    rw [eq_div_iff hD.ne']
    field_simp at horth
    linarith
  refine Prod.ext h1 ?_
  rw [hw, h1]
  simp only [orthProj]
  field_simp

/-- Section 2.2: `p_x = β (βx + αy) / (α² + β²)`, for every point `(x, y)` of the plane. -/
lemma orthProj_fst (α β : ℕ) (v : ℝ × ℝ) :
    (orthProj α β v).1 =
      (β : ℝ) * ((β : ℝ) * v.1 + (α : ℝ) * v.2) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
  simp only [orthProj]
  ring

/-- Section 2.2: for a lattice point, `p_x = β p̃ / (α² + β²)` with `p̃ = βx + αy`. -/
lemma orthProj_toPlane_fst (α β : ℕ) (z : ℤ × ℤ) :
    (orthProj α β (toPlane z)).1 =
      (β : ℝ) * (ptilde α β z : ℝ) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
  simp only [orthProj, toPlane, ptilde]
  push_cast
  ring

/-- The projected point is `(p̃ / D) · (β, α)`. -/
lemma orthProj_toPlane (α β : ℕ) (z : ℤ × ℤ) :
    orthProj α β (toPlane z) =
      ((ptilde α β z : ℝ) / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)) • ((β : ℝ), (α : ℝ)) := by
  simp only [orthProj, toPlane, ptilde, Prod.smul_mk, smul_eq_mul]
  push_cast
  refine Prod.ext ?_ ?_ <;> ring

/-- Remark `rem:D`: `D` is the squared length of the direction vector `(β, α)`. -/
lemma euclidDist_direction_sq (α β : ℕ) :
    euclidDist (0, 0) ((β : ℝ), (α : ℝ)) ^ 2 = ((α ^ 2 + β ^ 2 : ℕ) : ℝ) := by
  rw [euclidDist, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- Sections 2.4 and 7.3: Euclidean distances between projected points are the absolute
differences of `p̃`, divided by `√D`. -/
theorem euclidDist_orthProj (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ) :
    euclidDist (orthProj α β (toPlane z)) (orthProj α β (toPlane w)) =
      |(ptilde α β z : ℝ) - (ptilde α β w : ℝ)| / Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
  have hD := sq_add_sq_pos α β hβ
  have hs : Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) ^ 2 = (α : ℝ) ^ 2 + (β : ℝ) ^ 2 :=
    Real.sq_sqrt hD.le
  -- the difference of the projected points is `((p̃ z − p̃ w) / D) • (β, α)`
  have hsq : ((orthProj α β (toPlane z)).1 - (orthProj α β (toPlane w)).1) ^ 2 +
      ((orthProj α β (toPlane z)).2 - (orthProj α β (toPlane w)).2) ^ 2 =
      (|(ptilde α β z : ℝ) - (ptilde α β w : ℝ)| /
        Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)) ^ 2 := by
    rw [div_pow, sq_abs, hs, orthProj_toPlane, orthProj_toPlane]
    simp only [Prod.smul_mk, smul_eq_mul]
    field_simp
    ring
  rw [euclidDist, hsq, Real.sqrt_sq (by positivity)]

/-- The first coordinates of two projected lattice points compare as their values `p̃`. -/
private lemma orthProj_toPlane_fst_le_iff (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ) :
    (orthProj α β (toPlane z)).1 ≤ (orthProj α β (toPlane w)).1 ↔
      ptilde α β z ≤ ptilde α β w := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  rw [orthProj_toPlane_fst, orthProj_toPlane_fst,
    div_le_div_iff_of_pos_right (sq_add_sq_pos α β hβ), mul_le_mul_iff_right₀ hβ', Int.cast_le]

/-- Strict version of `orthProj_toPlane_fst_le_iff`. -/
private lemma orthProj_toPlane_fst_lt_iff (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ) :
    (orthProj α β (toPlane z)).1 < (orthProj α β (toPlane w)).1 ↔
      ptilde α β z < ptilde α β w := by
  rw [← not_le, ← not_le, orthProj_toPlane_fst_le_iff α β hβ]

/-- Two lattice points have the same projection if and only if they have the same `p̃`. -/
private lemma orthProj_toPlane_eq_iff (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ) :
    orthProj α β (toPlane z) = orthProj α β (toPlane w) ↔ ptilde α β z = ptilde α β w := by
  constructor
  · intro hzw
    exact le_antisymm ((orthProj_toPlane_fst_le_iff α β hβ z w).mp (by rw [hzw]))
      ((orthProj_toPlane_fst_le_iff α β hβ w z).mp (by rw [hzw]))
  · intro hzw
    rw [orthProj_toPlane, orthProj_toPlane, hzw]

/-- `euclidDist_orthProj` without the absolute value: the Euclidean distance between two
projected lattice points in the order of the line is the integer gap, divided by `√D`. -/
private lemma euclidDist_orthProj_of_le (α β : ℕ) (hβ : 0 < β) (z w : ℤ × ℤ)
    (hzw : ptilde α β w ≤ ptilde α β z) :
    euclidDist (orthProj α β (toPlane z)) (orthProj α β (toPlane w)) =
      ((ptilde α β z - ptilde α β w : ℤ) : ℝ) / Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
  have hzw' : (ptilde α β w : ℝ) ≤ (ptilde α β z : ℝ) := by exact_mod_cast hzw
  rw [euclidDist_orthProj α β hβ, abs_of_nonneg (sub_nonneg.mpr hzw'), Int.cast_sub]

/-- Dividing by a nonzero constant is injective on the integers, so it does not change
periods (`hasPeriodLengthOf_comp_injective`).  The constant is `√D` in this file and `β` in
`Dichotomy.lean`. -/
lemma intCast_div_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun n : ℤ => (n : ℝ) / c) :=
  fun _ _ hmn => Int.cast_injective ((div_left_inj' hc).mp hmn)

/-- `√D` is not zero. -/
private lemma sqrt_sq_add_sq_ne_zero (α β : ℕ) (hβ : 0 < β) :
    Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) ≠ 0 :=
  (Real.sqrt_pos.mpr (sq_add_sq_pos α β hβ)).ne'

/-- Section 2.2: the order of the projected points along the line is the order of `p̃`. -/
lemma monotone_orthProj_fst_iff (α β : ℕ) (hβ : 0 < β) (f : ℤ → ℤ × ℤ) :
    Monotone (fun i => (orthProj α β (toPlane (f i))).1) ↔
      Monotone (fun i => ptilde α β (f i)) := by
  constructor
  · intro hf a b hab
    exact (orthProj_toPlane_fst_le_iff α β hβ _ _).mp (hf hab)
  · intro hf a b hab
    exact (orthProj_toPlane_fst_le_iff α β hβ _ _).mpr (hf hab)

/-- **Theorem `thm:main` for the Euclidean gap sequence.**  Enumerate the accepted lattice
points so that their orthogonal projections onto the line `f` are in nondecreasing order
along the line.  Then the sequence of Euclidean distances between consecutive projected
points has minimal period `eq:formula`. -/
theorem main_theorem_euclidean (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω})
    (he : Monotone (fun i => (orthProj α β (toPlane (e i))).1)) :
    HasPeriodLengthOf
      (fun i => euclidDist (orthProj α β (toPlane (e (i + 1)))) (orthProj α β (toPlane (e i))))
      (multisetPeriod α β ω) := by
  have he' : Monotone (fun i => ptilde α β (e i)) :=
    (monotone_orthProj_fst_iff α β hβ (fun i => (e i : ℤ × ℤ))).mp he
  -- the Euclidean gap is the integer gap `δ i ≥ 0`, divided by `√D`
  have hgap : (fun i => euclidDist (orthProj α β (toPlane (e (i + 1))))
      (orthProj α β (toPlane (e i)))) =
      fun i => ((ptilde α β (e (i + 1)) - ptilde α β (e i) : ℤ) : ℝ) /
        Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
    funext i
    exact euclidDist_orthProj_of_le α β hβ _ _ (he' (by omega))
  rw [hgap,
    hasPeriodLengthOf_comp_injective (intCast_div_injective (sqrt_sq_add_sq_ne_zero α β hβ)),
    hasPeriodLengthOf_iff_hasPeriodLength]
  exact main_theorem_strip α β h hβ ω h_ω e he'

/-- **Theorem `thm:setperiod` for the Euclidean gap sequence.**  Enumerate the set of
projected points in increasing order along the line `f`.  Then the sequence of Euclidean
distances between consecutive points has minimal period `eq:setformula`. -/
theorem set_main_theorem_euclidean (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (g : ℤ → ℝ × ℝ) (hg : StrictMono (fun i => (g i).1))
    (hrange : Set.range g = (fun z : ℤ × ℤ => orthProj α β (toPlane z)) '' acceptedPoints α β ω) :
    HasPeriodLengthOf (fun i => euclidDist (g (i + 1)) (g i)) (setPeriod α β ω) := by
  -- every point `g i` is the projection of an accepted lattice point `z i`
  have hmem : ∀ i, ∃ z ∈ acceptedPoints α β ω, orthProj α β (toPlane z) = g i := fun i =>
    (Set.ext_iff.mp hrange (g i)).mp (Set.mem_range_self i)
  choose z hz hgz using hmem
  -- `s i = p̃ (z i)` enumerates the projected values in increasing order
  have hs : StrictMono (fun i => ptilde α β (z i)) := by
    intro a b hab
    have := hg hab
    simp only [← hgz] at this
    exact (orthProj_toPlane_fst_lt_iff α β hβ _ _).mp this
  have hsrange : Set.range (fun i => ptilde α β (z i)) = ptilde α β '' acceptedPoints α β ω := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨z i, hz i, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi⟩ : orthProj α β (toPlane w) ∈ Set.range g := by
        rw [hrange]
        exact ⟨w, hw, rfl⟩
      refine ⟨i, ?_⟩
      rw [← hgz i] at hi
      exact (orthProj_toPlane_eq_iff α β hβ _ _).mp hi
  -- the Euclidean gap is the integer gap `δ i > 0`, divided by `√D`
  have hgap : (fun i => euclidDist (g (i + 1)) (g i)) =
      fun i => ((ptilde α β (z (i + 1)) - ptilde α β (z i) : ℤ) : ℝ) /
        Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) := by
    funext i
    rw [← hgz (i + 1), ← hgz i]
    exact euclidDist_orthProj_of_le α β hβ _ _ (hs.monotone (by omega))
  rw [hgap,
    hasPeriodLengthOf_comp_injective (intCast_div_injective (sqrt_sq_add_sq_ne_zero α β hβ)),
    hasPeriodLengthOf_iff_hasPeriodLength]
  exact set_main_theorem_strip α β h hβ ω h_ω _ hs hsrange

/-- An enumeration as in `main_theorem_euclidean` exists. -/
theorem exists_euclidean_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω},
      Monotone (fun i => (orthProj α β (toPlane (e i))).1) := by
  obtain ⟨e, he⟩ := exists_strip_enumeration α β h hβ ω h_ω
  exact ⟨e, (monotone_orthProj_fst_iff α β hβ (fun i => (e i : ℤ × ℤ))).mpr he⟩

/-- An enumeration as in `set_main_theorem_euclidean` exists. -/
theorem exists_euclidean_set_enumeration (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) :
    ∃ g : ℤ → ℝ × ℝ, StrictMono (fun i => (g i).1) ∧
      Set.range g =
        (fun z : ℤ × ℤ => orthProj α β (toPlane z)) '' acceptedPoints α β ω := by
  obtain ⟨s, hs, hrange⟩ := exists_strip_set_enumeration α β h hβ ω h_ω
  -- every value `s i` is the projection `p̃ (z i)` of an accepted lattice point `z i`
  have hmem : ∀ i, ∃ z ∈ acceptedPoints α β ω, ptilde α β z = s i := fun i =>
    (Set.ext_iff.mp hrange (s i)).mp (Set.mem_range_self i)
  choose z hz hsz using hmem
  refine ⟨fun i => orthProj α β (toPlane (z i)), ?_, ?_⟩
  · intro a b hab
    change (orthProj α β (toPlane (z a))).1 < (orthProj α β (toPlane (z b))).1
    rw [orthProj_toPlane_fst_lt_iff α β hβ, hsz, hsz]
    exact hs hab
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨z i, hz i, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi⟩ : ptilde α β w ∈ Set.range s := by
        rw [hrange]
        exact ⟨w, hw, rfl⟩
      refine ⟨i, ?_⟩
      change orthProj α β (toPlane (z i)) = orthProj α β (toPlane w)
      rw [orthProj_toPlane_eq_iff α β hβ, hsz, hi]

end Euclidean

end CutAndProject
