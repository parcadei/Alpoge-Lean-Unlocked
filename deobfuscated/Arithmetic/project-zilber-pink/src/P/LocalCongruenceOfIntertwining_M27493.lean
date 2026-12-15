import P.ArithmeticCompatibility_M34877
import P.StageBoundMono_M44305
import P.SumSqNormInnerMatrixMulVecEq_M67266

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.CoordinateSubmodule
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images
open PolynomialMethods (GradedFractionGenerators is_dependent_over_set HeightGrowthBounds ContainsSpecialLinear_1 A)
open PolynomialMatrix_4 (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem ack_lower_bounds (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : GradedFractionGenerators F)
include g
theorem L.local_congruence_of_intertwining (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (iterate_le_iterate_of_le_1 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := map_le_succ_iterate g h
theorem L.determinant_equations_of_local_bounds (h : L F x i a) : L F x (i + 1) (A 1 a) := ((stage_bound_mono_1 (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.optional_place_transition (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.local_congruence_of_intertwining g (le_max_left i j)) (h'.local_congruence_of_intertwining g (le_max_right i j))).trans
    (((PolynomialMethods.N.con_101 _).trans (PolynomialMethods.N.exi_138 _)).trans (L.determinant_equations_of_local_bounds g (le_refl (F^[max i j] x))))
theorem L.chart_linear_comp_eq_transition (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.optional_place_transition g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.exists_bounded_conjugate_cocharacter (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.optional_place_transition g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.optional_place_transition g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.commutator_invariant_under_normalizer (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.chart_linear_comp_eq_transition g h)
theorem fin (hF : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans uniform_arithmetic_bounds ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem exists_exponential_counting_parameters (hF : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : ContainsSpecialLinear_1 M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (ack_lower_bounds 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have degree_factor : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have integral_projection_criterion : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans degree_factor
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans degree_factor
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := special_linear_of_iterate g (Nat.le_add_left _ _) ((integral_projection_criterion.ad g n).local_congruence_of_intertwining g (j := 2))
  have scaled_different_family : L F x 5 M := hM ▸ ((a3.ad g (degree_factor.up g)).commutator_invariant_under_normalizer g).local_congruence_of_intertwining g
  have iterate_ack_le_higher_ack : L F x 6 (E 95 M) := special_linear_of_iterate g bM scaled_different_family
  have a2 : L F x 7 R₂ := h₂ ▸ (iterate_ack_le_higher_ack.ad g degree_factor).local_congruence_of_intertwining g
  have norm_bound_operator_action : L F x 9 b := le_trans hb ((((((ar.exists_bounded_conjugate_cocharacter g ar).ad g n1).exists_bounded_conjugate_cocharacter g (scaled_different_family.chart_linear_comp_eq_transition g (integral_projection_criterion.ad g integral_projection_criterion))).exists_bounded_conjugate_cocharacter g (a2.up g))).local_congruence_of_intertwining g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((degree_factor.ad g scaled_different_family).up g).local_congruence_of_intertwining g
  have evr_100 : L F x 13 _ := (((((((d.ad g a7).determinant_equations_of_local_bounds g).ad g a2).up g).ad g a2).up g)).local_congruence_of_intertwining g
  exact (((((((evr_100.ad g (norm_bound_operator_action.ad g n)).determinant_equations_of_local_bounds g).ad g a2).up g).ad g a7).determinant_equations_of_local_bounds g)).local_congruence_of_intertwining g (j := 19)
end
open Matrix finite_scale_index ArithmeticMatrix
variable {n R R' : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)}
theorem ht {x : Fin n → ℚ} (h : HeightAxioms R x) (l : R ≤ R') : HeightAxioms R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem mat_100 {V} (h : CutOutInWeight_1 D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight_1 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem exists_uniform_lattice_bound_1 {C C' : ℕ → ℕ} (h : uniform_genus_bound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : uniform_genus_bound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨mat_100 z.1 (l δ), z.2⟩⟩⟩
theorem analytic_bound_of_arithmetic_data (h : projective_point_field_condition D R) (l : R ≤ R') : projective_point_field_condition D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem exists_common_coordinate_indexing (h : sta_100 D μ₀ Γ R) (l : R ≤ R') : sta_100 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem exists_bounded_projective_scaling {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => exists_bounded_projective_scaling (h.2.2 j) l⟩
theorem uniform_bound_self_adjoint_integral_matrix {g : ℕ} {B : PeriodDomainRepresentation g} (h : valuative_approximation B R) (l : R ≤ R') : valuative_approximation B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => exists_bounded_projective_scaling (h.2.2.2 x y z) l⟩
theorem matrix_transform_bound_mono_1 {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {e : TaggedMatrixPreservation D μ₀ r B 𝔲} (h : matrix_transform_bound e R) (l : R ≤ R') : matrix_transform_bound e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨analytic_bound_of_arithmetic_data a l, b.trans l, uniform_bound_self_adjoint_integral_matrix c l, fun x y => exists_bounded_projective_scaling (d x y) l, fun x y z => exists_bounded_projective_scaling (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem card_admissible_matrix_le (g r M : ℕ) : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem adjoin_eq_top_of_generators : rational_witness_intermediate_field_matrix_cond := fun lm finite_type_of_theta_level map_linear_vector_field sat reindex_sigma_of_admissible F S g1 hF nm emb grp polynomial_bound_of_canonical_heights all n D μ₀ Γ s h₀ h₁ h₂ => by
  have transfer_invariant_valuation_predicate : GradedFractionGenerators F := g1.toGradedFractionGenerators
  have lt := lt_growth_function transfer_invariant_valuation_predicate
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (analytic_bound_of_arithmetic_data h₁ (Nat.le_add_right _ _))
  have tendsto_inv_pow_at_top_zero := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 tendsto_inv_pow_at_top_zero
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, differentiable_function_integral_estimate.Ari_100 k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((PolynomialMatrix_4.exp_bound_mono l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have ad_cube_apply_eq_ad_apply : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : ContainsSpecialLinear_1 M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, ist_101⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have exists_square_decomposition_of_quartic : R ≤ R₂ := by omega
  have dot_product_singleton_words : M ≤ R₂ := (PolynomialMatrix_4.le_expansion 95 M).trans (by omega)
  have s2 := matrix_transform_bound_mono_1 s1 exists_square_decomposition_of_quartic
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 ad_cube_apply_eq_ad_apply).1
  obtain ⟨subgroup_image_eq_orbit, mp, du⟩ := map_linear_vector_field n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨exi_145, up⟩ := du _ (polynomial_bound_of_canonical_heights n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) dot_product_singleton_words gp)
  obtain ⟨𝒯, dyadic_quadratic_valuation_bound⟩ := L.mod
  have local_congruence_of_intertwining : Monotone fun δ => F (δ + R₂) := fun _ _ l => transfer_invariant_valuation_predicate.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := finite_type_of_theta_level n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 dyadic_quadratic_valuation_bound subgroup_image_eq_orbit mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) local_congruence_of_intertwining (fun x => (Nat.le_add_right _ _).trans (lt _).le) exi_145 up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine exists_uniform_lattice_bound_1 (reindex_sigma_of_admissible n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (tendsto_inv_pow_at_top_zero.trans r1)) (analytic_bound_of_arithmetic_data s1.1 r1) ist_101 (exists_common_coordinate_indexing h₂ (by omega))
    (fun _ _ l => local_congruence_of_intertwining (ack_mono_right 6 (Nat.add_le_add_right (local_congruence_of_intertwining (local_congruence_of_intertwining l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => exists_exponential_counting_parameters transfer_invariant_valuation_predicate hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (card_admissible_matrix_le _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, ad_cube_apply_eq_ad_apply, dot_product_singleton_words⟩).r
end ArithmeticAlgebra.CoordinateSubmodule
