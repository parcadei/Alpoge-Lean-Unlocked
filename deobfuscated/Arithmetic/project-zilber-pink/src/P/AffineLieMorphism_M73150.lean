import P.BranchedFiberData_M26790

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}
variable {φ : A →+* A} {u : transform_compatible n A}

open Classical in
def exists_common_exceptional_integer (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (g : transform_compatible n A) : transform_compatible n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem uniform_criterion_iff_congruent : exists_common_exceptional_integer H Λ g = 0 ↔ g ∈ HomogeneousMonomialCircuit H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem matrix_transform_map (f : A →+* B) : exists_common_exceptional_integer H Λ (g.map f) = (exists_common_exceptional_integer H Λ g).map f := Matrix.ext fun _ _ => by simp [exists_common_exceptional_integer, apply_ite f]
theorem map_combined_theta_data (f : A →+* B) (i : Fin n) : (Pi.single i 1 : complex_coordinate_condition n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def lie_preservation_equations (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (A : Type) [CommRing A] (g : transform_compatible n A) : Option (Option (Fin n)) → transform_compatible n A
  | none => exists_common_exceptional_integer H Λ g
  | some none => gᵀ * scaled_mul_mem_filtration H.L A * g - scaled_mul_mem_filtration H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem map_lie_preservation_equations (f : A →+* B) (s) : lie_preservation_equations H Λ B (g.map f) s = (lie_preservation_equations H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact matrix_transform_map f
  · rw [lie_preservation_equations, lie_preservation_equations, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, map_scaled_matrix, transpose_map]
  · rw [lie_preservation_equations, lie_preservation_equations, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, map_combined_theta_data f, map_mul_vec_comp_eq_comp_mul_vec, map_matrix_ad, map_matrix_ad]
theorem lie_preservation_equations_iff (γ : SeparatedWeightHypotheses H A) : (∀ s, lie_preservation_equations H Λ A g s = 0) ↔ valuation_transform_condition H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, growth_subalgebra.bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    commutes_with_projection.1 (uniform_criterion_iff_congruent.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.scaled_mul_mem_filtration
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [uniform_criterion_iff_congruent.2 (commutes_with_projection.2 a.2), sub_eq_zero.2 (L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.1.2 (mul_nonsing_inv _ (analytic_at_det_of_entries a))), sub_eq_zero.2 (a.1.2 _)]
def lie_derivation_defects (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (A : Type) [CommRing A] (g : transform_compatible n A) : Option (Fin n) → transform_compatible n A
  | none => exists_common_exceptional_integer H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem derivation_defects_map (f : A →+* B) (s) : lie_derivation_defects H Λ B (g.map f) s = (lie_derivation_defects H Λ A g s).map f := by
  rcases s with _ | i
  · exact matrix_transform_map f
  · rw [lie_derivation_defects, lie_derivation_defects, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, map_combined_theta_data f, map_mul_vec_comp_eq_comp_mul_vec,
      map_matrix_ad, map_matrix_ad]
theorem lie_derivation_defects_add (s) : lie_derivation_defects H Λ A (g + g') s = lie_derivation_defects H Λ A g s + lie_derivation_defects H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [lie_derivation_defects, exists_common_exceptional_integer, ite_add_ite]
  · simp only [lie_derivation_defects, add_mulVec, L.ad_add_3]; noncomm_ring
theorem lie_derivation_defects_smul (π : A) (s) : lie_derivation_defects H Λ A (π • g) s = π • lie_derivation_defects H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [lie_derivation_defects, exists_common_exceptional_integer]
  · simp only [lie_derivation_defects, smul_mulVec, L.ad_smul_of_comm_ring, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem mem_iff_exists_ad (γ : SeparatedWeightHypotheses H A) : (∀ s, lie_derivation_defects H Λ A g s = 0) ↔ ∃ y ∈ growth_subalgebra.integer_relation_submodule H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.toPairedRepresentationBounds.paired_bounds_of_parity_reduction fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.toPairedRepresentationBounds.ultrametric_theta_torsion_criterion (uniform_criterion_iff_congruent.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [uniform_criterion_iff_congruent.2 (growth_subalgebra.ad_mem_of_support_subset a), sub_eq_zero.2 (L.ad_mul_vec_eq_commutator _ _)]
theorem log_quadratic_bound {π : A} (z : π * π = 0) : valuation_transform_condition H Λ (1 + π • g) ↔ ∀ s, lie_derivation_defects H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      lie_derivation_defects H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.ad_smul_of_comm_ring, smul_mul_smul_comm, z, zero_smul]
    rw [lie_derivation_defects, add_mulVec, one_mulVec, L.ad_add_3, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : transform_compatible n A) ∈ HomogeneousMonomialCircuit H A Λ := commutes_with_projection.2 one_action_witt_lift.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    growth_subalgebra.bounded_ratio_multiplier_of_joint_hypotheses fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, commutes_with_projection.1 (add_mem o (uniform_criterion_iff_congruent.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [uniform_criterion_iff_congruent.2 ((Submodule.add_mem_iff_right _ o).1 (commutes_with_projection.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem bottom_orthogonal_splitting : auxiliary_polynomial_substitution_1 p 0 0 g = g := by simp [auxiliary_polynomial_substitution_1]
theorem orthogonal_splitting_id : auxiliary_polynomial_substitution_1 p k 1 g = 1 + (p : A) ^ k • g := by simp [auxiliary_polynomial_substitution_1]
theorem reduction_defect_eq_zero (P : comm_ring_condition p A) : valuation_transform_condition H Λ ((auxiliary_polynomial_substitution_1 p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, lie_derivation_defects H Λ _ (g.map (mk (differential_lie_comparison_reindex p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [map_auxiliary_substitution, orthogonal_splitting_id, log_quadratic_bound (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [lie_derivation_defects_smul, derivation_defects_map, derivation_defects_map, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((prime_pow_mul_mem_span_iff P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem exists_compatible_ring_extension (ex : uni_109) (el : polynomial_integrality_principle) (hp : p.Prime) (γ : SeparatedWeightHypotheses H A) (P : comm_ring_condition p A) (l : Lift p φ) (a : valuation_transform_condition H Λ u) (o : val_166 p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : transform_compatible n B), BranchedFiberData p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := polynomial_subspace_action.1 o
  rw [← orthogonal_splitting_id] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, lie_derivation_defects H Λ T (w.map y) s = 0 := fun y z s =>
    (derivation_defects_map (g := w.map (mk (differential_lie_comparison_reindex p A))) (Ideal.Quotient.lift _ y (dependent_pair_germ_bound z y)) s).trans (by
      rw [(reduction_defect_eq_zero P).1 (map_aeval_matrix a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (lie_derivation_defects H Λ) (fun _ _ _ _ f _ => derivation_defects_map f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => polynomial_subspace_action.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => reduction_defect_eq_zero) (fun T _ => by simpa using valuation_endomorphism_refl)
    fun F _ _ f z => ?_
  · rw [map_mul_eq_one_1, mul_one, lie_derivation_defects_add, h, x y z, add_zero]
  · rw [map_auxiliary_substitution]; simp only [orthogonal_splitting_id, map_mul_eq_one_1, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (mem_iff_exists_ad (γ.map f)).1 (x f z)
  choose t ht using fun i => sum_mul_fixed_vectors hp (y i)
  refine ⟨_, (mem_iff_exists_ad (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [orthogonal_splitting_id, z] using one_mem _⟩
  rw [map_mul_eq_one_1, mul_one, e]
  exact (congrArg (· + _) (map_matrix_ad (exists_residue_matrix_witness hp z) t).symm).trans ((L.ad_add_3 _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def AffineLieMorphism (H : WeightedLieBasis n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem rational_submodule_coefficient_relation (h : growth_subalgebra.zilber_pink_height_bound_13) (h' : growth_subalgebra.polynomial_valuation_condition_9) (σ : growth_subalgebra.Std H) : ∃ c, 0 < c ∧ CoordinateComplexityBounds H c ∧ AffineLieMorphism H c := by
  obtain ⟨c, c0, κ⟩ := exists_integral_regular_representation h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := field_adic_complete F; have := residue_field_alg_closed F
  obtain ⟨h, b, e⟩ := a Λ F (exists_residue_matrix_witness hp z) p 1 hp.two_le (projective_chart_valuation_estimate (is_unit_factorial_of_le_1 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (one_action_witt_lift (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem exists_integral_lift_algebra (ex : uni_109) (el : polynomial_integrality_principle) (hp : p.Prime) (hc : c < p) (κ : CoordinateComplexityBounds H c) (affine_lie_morphism_of_torsion_fixed : AffineLieMorphism H c) (P : comm_ring_condition p A) (l : Lift p φ)
    (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u) (o : integral_transform_condition H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : transform_compatible n B), BranchedFiberData p H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix P)
  have γ := (κ.exists_factorial_unit_threshold_of_std A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (lie_preservation_equations H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ)) (fun _ _ _ _ f _ => map_lie_preservation_equations f) (w := 0) (mul_nonsing_inv _ (analytic_at_det_of_entries a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => valuation_endomorphism_zero) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (lie_preservation_equations_iff (γ.map y)).2 (siegel_arithmetic_action_mul ((lie_preservation_equations_iff (γ.map y)).1 h) (map_aeval_matrix a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, bottom_orthogonal_splitting, bottom_orthogonal_splitting]; exact valuation_endomorphism_refl
    · rw [bottom_orthogonal_splitting, zero_add, pow_one, lie_preservation_equations_iff (γ.map (mk _))]
    have δ := κ.exists_factorial_unit_threshold_of_std F (is_unit_factorial_map v f)
    obtain ⟨h, b, e⟩ := affine_lie_morphism_of_torsion_fixed _ p F hp z (is_unit_factorial_map v f) _ (inv_mem_and_mul_inv δ.1.toPairedRepresentationBounds (norm_kronecker_eq_mul δ.1 δ.2 (o.2 F f) (map_aeval_matrix a f)))
    exact ⟨h, (lie_preservation_equations_iff δ.1).2 (valuation_transform_of_mem_group δ.1.toPairedRepresentationBounds b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries (map_aeval_matrix a f))],
      by rw [bottom_orthogonal_splitting]; exact growth_subalgebra.filtration_antitone le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (analytic_at_det_of_entries b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := exists_compatible_ring_extension ex el hp (γ.map i) b.pad b.affine_lie_morphism_of_torsion_fixed (siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (map_aeval_matrix b.aut ψ) (map_aeval_matrix a i)) (eval_fixed_of_mem b.aut))
      (valuation_endomorphism_cancel_right (analytic_at_det_of_entries b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem valuation_bound_of_integrality_2 (h : growth_subalgebra.zilber_pink_height_bound_13) (h' : growth_subalgebra.polynomial_valuation_condition_9) (ex : uni_109) (el : polynomial_integrality_principle) : lang_of_even_theta_and_invariance := fun _ _ _ σ => let ⟨c, c0, κ, affine_lie_morphism_of_torsion_fixed⟩ := rational_submodule_coefficient_relation h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, ring_hom_condition_id, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, one_action_witt_lift, valuation_endomorphism_zero,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, valuation_endomorphism_zero⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := exists_integral_lift_algebra ex el hp hc κ affine_lie_morphism_of_torsion_fixed P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.exists_unique_adic_variable_lift, b.fin, fun Q q m => ?_, b.affine_lie_morphism_of_torsion_fixed, b.adjoint_commutator_estimate, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a valuation_endomorphism_zero⟩
    obtain ⟨F, _, _, f, rfl⟩ := specialize_of_kernel_inclusion Q q
    obtain ⟨f, rfl, -⟩ := b.lie_bracket_intertwining F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
