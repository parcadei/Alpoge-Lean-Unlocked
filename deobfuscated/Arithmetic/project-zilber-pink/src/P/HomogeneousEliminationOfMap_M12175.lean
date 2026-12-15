import P.ExistsMultipleOfEigenvalueMem_M92490
import P.FieldRangeLeOfRatiosGenerate_M44683

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
open finite_scale_index PolynomialMethods.K PolynomialMethods.AckermannBounds_1 Matrix MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem eventually_ring_hom_mono (h : EventuallyRingHom R a) (l : R ≤ R') : EventuallyRingHom R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => is_dependent_over_set_mono_1 (u.2 i) l⟩⟩
theorem homogeneous_elimination_of_map (h : EventuallyRingHom R a) (p : HomogeneousEliminationData a a') : EventuallyRingHom R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨exists_factorial_unit_bound p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem homogeneous_equivalence_triple_product (h : HomogeneousEliminationData a a') (k : HomogeneousEliminationData b b') (l : HomogeneousEliminationData c c') : HomogeneousEliminationData (exists_combined_theta_data a b c) (exists_combined_theta_data a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [exists_combined_theta_data, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem eventual_bound_triple_product (g : ContainsSpecialLinear_1 R) (n : exists_combined_theta_data a b c ≠ 0) (h : EventuallyRingHom R a) (k : EventuallyRingHom R b) (l : EventuallyRingHom R c) : EventuallyRingHom (A 1 R) (exists_combined_theta_data a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := dependent_finset_prod_1 (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine is_dependent_over_set_mono_1 ((congrArg _ ?_).mp this) (special_linear_small_rank g)
  simp only [exists_combined_theta_data, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem lattice_comparison_of_point {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : HomogeneousEliminationData (s y) a) : IsSymplecticLatticeComparison X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [ev_algebra_map_mul h, v y hy, mul_zero]
theorem normalized_monomial_smul (n : a ≠ 0) : ∃ i p, HomogeneousEliminationData a p ∧ p i = 1 ∧ ∀ q, HomogeneousEliminationData a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem bounded_pair_of_isolated_product (iso : square_corner_polynomial_hypothesis) {T : (κ × κ' × κ' → ℂ) → Prop} (d : bounded_automorphy_condition R T) (a0 : a ≠ 0) (exi_122 : b ≠ 0) (h : ∀ p₁ p, HomogeneousEliminationData a p₁ → HomogeneousEliminationData b p →
    T (exists_combined_theta_data p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (exists_combined_theta_data q.1 q.2 q.2) → HomogeneousEliminationData a q.1 ∧ HomogeneousEliminationData b q.2) : EventuallyRingHom (A 16 R) b := by
  obtain ⟨⟨i, p₁, bracket_quadratic_form_le, e1, u1⟩, j, p, q, e, u⟩ := And.intro (normalized_monomial_smul a0) (normalized_monomial_smul exi_122)
  have : ScaleDominates (det_102 g) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 g) d).comp
  have k : bounded_automorphy_condition (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := bounded_relation_estimate g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.le_expanded_bound_of_level_le 1 R)) (bound_of_contains_special_linear g _) k ⟨e1, e, (h _ _ bracket_quadratic_form_le q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ bracket_quadratic_form_le q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact homogeneous_elimination_of_map ⟨exists_factorial_unit_bound q exi_122, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (zero_free_polydisc_iff_ring_bifiltration q)
theorem exists_bounded_matrix_realizing_relation {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, EventuallyRingHom R (z y) ∧ EventuallyRingHom R (z' y)) {L : Matrix κ κ' ℂ} (h_loc_19327 : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ dependent_automorphy_entries ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 uniform_bound_self_adjoint_integral_matrix using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : ScaleDominates (det_102 g) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 g) (x y) 0 := fun y => ⟨fun i => hx y ▸ uniform_bound_self_adjoint_integral_matrix y i.1⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : bounded_automorphy_condition (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := bounded_relation_estimate g
  have c1 : smooth_transition_chain_rule ℂ Unit ≤ A 1 R := bound_of_contains_special_linear g _
  have c2 : smooth_transition_chain_rule ℂ (Matrix κ κ' ℂ) ≤ A 1 R := bound_of_contains_special_linear g _
  have evr_100 : ContainsSpecialLinear_1 (A 1 R) := g.trans (P.le_expanded_bound_of_level_le 1 R)
  have l := P.le_expanded_bound_of_level_le 2 (A 1 R)
  obtain ⟨L', ⟨l1, exists_square_decomposition_of_quartic⟩, exi_119⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ evr_100 c1 c2 _ k () () L ⟨h_loc_19327, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ (evr_100.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) exi_119, fun y hy i j => ?_⟩
  have := exists_square_decomposition_of_quartic ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem eventual_bound_mul_vec {L : Matrix κ κ' ℂ} (l : dependent_automorphy_entries ℂ R L) (h : EventuallyRingHom R b) (z : L *ᵥ b ≠ 0) : EventuallyRingHom (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : ScaleDominates (det_102 g) (Fintype.card κ') 0 := ⟨n'⟩
  have : BoundedProjectionData ℂ (det_102 g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : BoundedProjectionData ℂ (det_102 g) L 0 := ⟨l⟩
  have k : dependent_automorphy_entries ℂ ((det_102 g).arithmetic_function_family_of_intertwining 9) (L *ᵥ x) := exists_uniform_bound_of_small_sq_integral _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => is_dependent_over_set_mono_1 (k (i, ())) (special_linear_bound_aux g 9)⟩

end PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
