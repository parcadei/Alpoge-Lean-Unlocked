import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.PrimeSetMetric
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E.RationalUltrascale (FilteredValuationUnit)

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem dist_translated_sum_nonpos {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_loc_20866 : (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z) (h_loc_5717 : dist h V ≤ c * isi_100 z)
    (hzV : matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := pairing_box_add_of_opposite h (c • z) V
  rw [matrix_family_bilinear_form_smul_right] at hy
  have hn := norm_add_sq_1 (c • z) V
  rw [gauss_valuation_smul, bilinear_form_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * isi_100 z) ^ 2 := pow_le_pow_left₀ dist_nonneg h_loc_5717 2
  rw [dist_sq_eq_symm_integral] at hsq
  have hd := dist_sq_eq_symm_integral h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_double_eq_sqrt {z V : X} {κ : ℝ}
    (h_le_4700 : matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_eq_symm_integral V ((2 : ℝ≥0) • z)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right, ← pairing_self_eq_norm_sq, matrix_family_pairing_comm V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_le_4700]
  ring_nf

theorem dist_sum_double_le (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← smul_add_smul_same c 2 z]
  simpa using dist_translate_scaled_sum (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem quadratic_form_estimate {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_loc_20866 : (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z) (h_loc_5717 : dist h V ≤ c * isi_100 z)
    (hzV : matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ) (h_le_4700 : matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (dist_translated_sum_nonpos h_loc_20866 h_loc_5717 hzV) (dist_sum_double_le z V c)
    _ = √(2 * κ) := by rw [zero_add, dist_double_eq_sqrt h_le_4700]

omit [Had_100 X] in
theorem dist_smul_self {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * isi_100 x := by
  have h := MetricCone.measure_lower_bound c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.isi_100, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : PrimeLocalAnalysis.prime_measure_space_2 p)

theorem interpolant_two_initial_values {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfect_field_interpolant p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hei_103 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.finite_point_modification_stable p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v wed_100
    simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
    rcases wed_100 with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v wed_100 hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 wed_100
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeLocalAnalysis.finite_modification_pair p _ s hei_103).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem dist_interpolant_le_sum {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfect_field_interpolant p N z s) (perfect_field_interpolant p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.dist_finite_modification_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem witt_pair_sum_bound (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : witt_vector_ring p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, isi_100 (u v.succ.succ) := by
  have hK : Function.Injective (fun v => residue_point_over_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_loc_7251 := interpolant_two_initial_values W hK (u 0) (u 1) (witt_to_projective_point s)
  calc dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1)
      = dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s))
          (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u' (witt_to_projective_point s)) := by rw [h_loc_7251]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_interpolant_le_sum W hK u u' _
    _ = ∑ v : Fin k, MetricCone.isi_100 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.isi_100]

end Strong

section ObservableFiltrationHypotheses
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem incidence_operator_top {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    weighted_incidence_operator top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [weighted_incidence_operator]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem incidence_operator_eq_of_not_top {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : weighted_incidence_operator top bot c w α l = w α l := by
  simp [weighted_incidence_operator, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem eq_of_top_bot_and_compl {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (h_exists_14 : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact h_exists_14 α h h'

omit [Fintype B] [DecidableEq σ] in
def bottom_coordinate_function (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem diagonal_weight_bot {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    bottom_coordinate_function bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem value_eq_one_off_range {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    bottom_coordinate_function bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def splitting_coordinates (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  weighted_incidence_operator bot top (fun _ => 1) (scale_family (bottom_coordinate_function bot (y - x)) (weighted_incidence_operator top bot (fun _ => x) w))

theorem splitting_coordinates_apply_other {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : splitting_coordinates top bot x y w α l = w α l := by
  rw [splitting_coordinates, incidence_operator_eq_of_not_top _ _ _ h', scale_family, value_eq_one_off_range _ h',
    one_mul, incidence_operator_eq_of_not_top _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjoint_span_image_1 : ∀ β β', top β ≠ bot β')
include ht disjoint_span_image_1

theorem top_coordinate_update (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    splitting_coordinates top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [splitting_coordinates, incidence_operator_eq_of_not_top _ _ _ (fun β' => (disjoint_span_image_1 β β').symm), scale_family,
    value_eq_one_off_range _ (fun β' => (disjoint_span_image_1 β β').symm), one_mul, incidence_operator_top ht]

include hb in
theorem splitting_coordinates_bot (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    splitting_coordinates top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [splitting_coordinates, incidence_operator_top hb, scale_family, scale_family, diagonal_weight_bot hb,
    value_eq_one_off_range _ (fun β' => (disjoint_span_image_1 β β').symm), incidence_operator_top ht,
    incidence_operator_eq_of_not_top _ _ _ (fun β' => disjoint_span_image_1 β' β)]
  ring

end ObservableFiltrationHypotheses

section Swap
variable {σ B : Type} {top bot : B → σ}

def swap_blocks (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem swap_blocks_apply_top (ht : Function.Injective top) (β : B) :
    swap_blocks top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem swap_blocks_apply_bot (hb : Function.Injective bot) (disjoint_span_image_1 : ∀ β β', top β ≠ bot β')
    (β : B) : swap_blocks top bot (bot β) = top β := by
  rw [swap_blocks, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjoint_span_image_1 β' β e, hb.extend_apply]

theorem swap_blocks_fixed {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    swap_blocks top bot α = α := by
  rw [swap_blocks, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem swap_blocks_involutive_of_disjoint_ranges (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjoint_span_image_1 : ∀ β β', top β ≠ bot β') : Function.Involutive (swap_blocks top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [swap_blocks_apply_top ht, swap_blocks_apply_bot hb disjoint_span_image_1]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [swap_blocks_apply_bot hb disjoint_span_image_1, swap_blocks_apply_top ht]
  simp only [not_exists] at h h'
  rw [swap_blocks_fixed h h', swap_blocks_fixed h h']

theorem splitting_coordinates_comp_swap {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjoint_span_image_1 : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    splitting_coordinates top bot x y w ∘ swap_blocks top bot = splitting_coordinates top bot y x w := by
  refine eq_of_top_bot_and_compl (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, swap_blocks_apply_top ht, splitting_coordinates_bot ht hb disjoint_span_image_1,
      top_coordinate_update ht disjoint_span_image_1]
  · funext l
    simp only [Function.comp_apply, swap_blocks_apply_bot hb disjoint_span_image_1, splitting_coordinates_bot ht hb disjoint_span_image_1,
      top_coordinate_update ht disjoint_span_image_1]
  · funext l
    simp only [Function.comp_apply, swap_blocks_fixed h h', splitting_coordinates_apply_other _ _ _ h h']

end Swap

section Frames
variable {A : MaskedCoefficientBounds} {𝒜 σ : Type} (P : A.IntegralFieldRealization)

theorem projective_direction_scale {w : σ → 𝒜 → A.Pol_101} {u : σ → A.Pol_101} (hw : projective_direction_relation P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : projective_direction_relation P (scale_family u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := PrimeLocalAnalysis.padic_matrix_set_transform P.1))
  unfold projective_direction_relation IntegralDifferentialBasis at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [scale_family, WittVector.mul_coeff_zero, Units.smul_def]

theorem is_unit_transformed_coefficient {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.Pol_101}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (bottom_coordinate_function bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [diagonal_weight_bot hb]
  · rw [value_eq_one_off_range _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem paired_row_transform_of_factorization {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjoint_span_image_1 : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.Pol_101) (Q c : A.Pol_101)
    (t : witt_vector_ring P.1) (h : P.2 Q * t = P.2 c) :
    paired_row_transform top bot t (Matrix.of fun α l => P.2 (scale_family (bottom_coordinate_function bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (scale_family (bottom_coordinate_function bot Q) (weighted_incidence_operator top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [paired_row_transform, weighted_incidence_operator, scale_family, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, diagonal_weight_bot hb, value_eq_one_off_range _ (fun β' => (disjoint_span_image_1 β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : SubobjectIntervalQuotient A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem residue_unit_weight_estimate {P : A.IntegralFieldRealization} (hP : P ∈ S.W) {E : prime_power_residue_family_condition A n P 𝒜}
    (eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω) {w : σ → 𝒜 → A.Pol_101} {u : σ → A.Pol_101} (hw : projective_direction_relation P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.field_range_le_of_ratios_generate (scale_family u w) a P E = S.field_range_le_of_ratios_generate w a P E := by
  have e := (S.cont P hP).exists_nonsingular_derivative_matrix.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) eventually_norm_sub_fderiv_le_second_variable
    hw hu
  simp only [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, scale_family, map_mul]
  exact e

end Frames
theorem is_unit_sub_of_distinct_residues {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_ring p) - (b : witt_vector_ring p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a : ZMod p) =
      algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective e'

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.PrimeSetMetric
