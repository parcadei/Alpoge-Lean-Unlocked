module
public import P.IntegralMatrixWitness_M46906
public import P.LieRepresentationOfAdjointGeneration_M68421
public import P.WeightedFiltrationMonotone_M35972
public import P.ContDiffClmApplyOfContDiff_M74472

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.V.ArithmeticReduction w_arith.V.local_taylor_congruence
  w_arith.V.local_taylor_congruence.PolynomialRelations_2 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

private theorem projective_ideal_witt_bound (hfix : support_coeff_mem_filtration) (hlift : intermediate_field_integrality_condition)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : projective_ideal_condition 𝓜 I) (hC : projective_ideal_condition_1 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : graded_configuration_bound I c) :
    ∃ ρ : WittCoordinateLift p Φ (Pol_101 (AnalyticCoordinateData K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (variable_count 𝓜 * finrank_adjoin_le_card_of_galois_labels p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittCoordinateLift p (Fin s) A) (Θ : WittVector p A)
        (v : WittCoordinateLift p Φ A), DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mat_100 fun _ : Fin s => n, t ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (scale_eq_1 : WittVector p A) (v' : WittCoordinateLift p Φ A),
          DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) scale_eq_1 v' ∧
          ∀ f, MonicPlaneModel n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, gradient_eq_fderiv_sum, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set h_loc_6094 := witt_coefficient_filtration p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h_cont_57 : Monotone h_loc_6094.F := MultivariatePolynomial_2.monotone_weight_filtration _
  set v₀ : WittCoordinateLift p Φ (AnalyticCoordinateData K (m + 1) Φ) := exists_universal_support_polynomial p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (AnalyticCoordinateData K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (AnalyticCoordinateData K (m + 1) Φ)) (c g) with h_arg_7368
  have hv₀ : ∀ f, v₀ f ∈ (witt_vector_filtration h_loc_6094 m).F 1 := fun f =>
    (witt_coeff_universal_support (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).ideal_morphism_transport
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (witt_vector_filtration h_loc_6094 m).F 1 := fun g =>
    monotone_induced_filtration h_cont_57 m zero_le_one (MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (S := AnalyticCoordinateData K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (witt_vector_filtration h_loc_6094 m).F 1 := fun i => hv₀ _
  have h_mem_2028 : v₀ fa - v₀ fa' ∈ (witt_vector_filtration h_loc_6094 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h_loc_16179 : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AnalyticCoordinateData K (m + 1) Φ)),
      N ∈ (ring_filtration_of_submodules (witt_vector_filtration h_loc_6094 m) (fun _ : Unit ⊕ Fin s => 0) 0).F (fixed_polynomial_degree_bound 𝓜) →
        ∀ a, MultivariatePolynomial_2.witt_coefficient_condition h_loc_6094 (fixed_polynomial_degree_bound 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mem_weighted_polynomials_iff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (AnalyticCoordinateData K (m + 1) Φ) Unit (Fin s) h_loc_6094 m (fixed_polynomial_degree_bound 𝓜) t
    (fun _ => distinguished_variable_polynomial 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ gradient_eq_fderiv_sum)) h_cont_57
    (fun _ => h_loc_16179 _ (coordinate_polynomial_mem_filtration 𝓜 (witt_vector_filtration h_loc_6094 m) (monotone_induced_filtration h_cont_57 m) hc₀ hT₀ h_mem_2028
      (hv₀ gradient_eq_fderiv_sum)))
    (fun _ a ha => coordinate_polynomial_mem_block_ideal 𝓜 _ _ _ _ a ha)
  obtain ⟨η', complex_coordinates⟩ := hfix p (AnalyticCoordinateData K (m + 1) Φ) Unit (Fin s) h_loc_6094 m (fixed_polynomial_degree_bound 𝓜) t
    (fun _ => auxiliary_shift_polynomial 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h_cont_57
    (fun _ => h_loc_16179 _ (auxiliary_polynomial_mem_filtration 𝓜 (witt_vector_filtration h_loc_6094 m) (monotone_induced_filtration h_cont_57 m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => auxiliary_polynomial_mem_block_ideal 𝓜 _ _ _ a ha)
  set h_loc_903 := exists_universal_support_polynomial p (fun _ : Fin s => m + 1) (AnalyticCoordinateData K (m + 1) Φ) with h_arg_13173
  set map_of_real_mul : WittVector p (AnalyticCoordinateData K (m + 1) Φ) →+*
      WittVector p (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h_loc_9084
  set ρ : WittCoordinateLift p Φ (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => lie_representation_of_adjoint_generation 𝓜 (map_of_real_mul ∘ c₀)
    (fun i => map_of_real_mul (v₀ (𝓜.fr 𝓜.root i))) (map_of_real_mul (v₀ fa - v₀ fa')) (map_of_real_mul (v₀ fb)) (map_of_real_mul ∘ v₀) h_loc_903
    (η ()) (η' ()) f
    with h_arg_4263
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := ring_filtration_of_submodules h_loc_6094 (relation_term_weight_2 p : RelationTerm (fun _ : Fin s => m + 1) → ℕ) (2 * (fixed_polynomial_degree_bound 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := weighted_filtration_monotone_1 h_cont_57 _ _
    have hC' : ∀ {w γ'}, w ∈ (witt_vector_filtration h_loc_6094 m).F γ' → map_of_real_mul w ∈ (witt_vector_filtration Ψ m).F γ' := fun hw j hj => by
      change (map_of_real_mul _).coeff j ∈ Ψ.F _
      rw [h_loc_9084, WittVector.map_coeff]; exact constant_mem_filtration _ _ (hw j hj)
    have h_mem_1444 : ∀ i, h_loc_903 i ∈ (witt_vector_filtration Ψ m).F 0 := fun i j hj => by
      have h : (h_loc_903 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h_arg_13173, exists_universal_support_polynomial, hj]
      change (h_loc_903 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact variable_mem_weight_filtration_of_add_eq_zero h_cont_57 _ (by positivity) _
    have h_loc_23019 : ∀ ζ : WittCoordinateLift p Unit (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ h_loc_6094.F (2 * (fixed_polynomial_degree_bound 𝓜 : ℤ) * ∑ k, (exists_ring_maps_with_nilpotent_images p J k : ℤ))) →
          ζ () ∈ (witt_vector_filtration Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (exists_ring_maps_with_nilpotent_images p J k : ℤ)) = (Finsupp.weight (relation_term_weight_2 p) J : ℤ) := by
        rw [← sum_coordinate_weights_eq_weight, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h_mem_1564 : ∀ f, ρ f ∈ (witt_vector_filtration Ψ m).F (1 + (coefficient_complexity_3 (𝓜.el f) + 1)) := fun f =>
      adjoint_expression_mem_filtration 𝓜 (witt_vector_filtration Ψ m) (monotone_induced_filtration hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' h_mem_2028)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h_mem_1444 (h_loc_23019 η fun j hj => (hη () j hj).2.1)
        (h_loc_23019 η' fun j hj => (complex_coordinates () j hj).2.1) f
    set G := uniform_depth_filtration p (AnalyticCoordinateData K (m + 1) Φ) (Fin s) (m + 1) with h_arg_8043
    have htop : ∀ w, w ∈ (witt_vector_filtration (p := p) G m).F 0 := fun w j _ => by
      simpa using atlas_polynomial_mem_level_zero (w.coeff j)
    set h_loc_25157 := filtration_ideal (witt_vector_filtration G m) htop (-1)
    have h_mem_1432 : ∀ i, h_loc_903 i ∈ h_loc_25157 := fun i j hj => witt_variable_coeff_mem_filtration i hj
    have h_loc_14308 : ∀ ζ : WittCoordinateLift p Unit (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ weighted_polynomial_submodule_1 p (fun _ : Fin s => m + 1) (AnalyticCoordinateData K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ h_loc_25157 := fun ζ h j hj => degree_bound_mem_depth_filtration (h j hj)
    have h_mem_2123 : ∀ f, ρ f ∈ h_loc_25157 := fun f => adjoint_expression_mem_ideal 𝓜 h_loc_25157 _ _ _ _ _ h_mem_1432
      (h_loc_14308 η fun j hj => (hη () j hj).1) (h_loc_14308 η' fun j hj => (complex_coordinates () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (relation_term_weight_2 p) a := by
      have h1 := h_mem_2123 f j hj'
      have h2 : (ρ f).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (AnalyticCoordinateData K (m + 1) Φ) fun v : RelationTerm (fun _ : Fin s => m + 1) =>
          -(relation_term_weight_2 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [h_arg_8043, uniform_depth_filtration] using h1
      exact (MultivariatePolynomial_2.mem_neg_filtration_iff).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases blo_104 : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 blo_104]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (relation_term_weight_2 p) J : ℤ) := by
        exact_mod_cast hG J blo_104
      have h_loc_2026 : (coefficient_complexity_3 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => coefficient_complexity_3 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => coefficient_complexity_3 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          h_loc_6094.F ((variable_count 𝓜 * Finsupp.weight (relation_term_weight_2 p) J : ℕ) : ℤ) := by
        refine h_cont_57 ?_ (h_mem_1564 f j hj' J)
        push_cast at hw ⊢
        simp only [variable_count]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (coefficient_complexity_3 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (coefficient_complexity_3 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => coefficient_complexity_3 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (relation_term_weight_2 p) J : ℤ))
        nlinarith
      have h_le_4465 := (MultivariatePolynomial_2.mem_weighted_filtration_iff (w := weighted_monomial_index p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [weight_filtration_1, mem_restrictSupport_iff]
      intro a ha
      have h1 := h_le_4465 a (Finset.mem_coe.1 ha)
      have h2 := weight_mul_prime_eq (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := scaled_weight_eq_weights (p := p) J
      have hind : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
      rw [hind] at h2
      change finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (variable_count 𝓜 : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (weighted_monomial_index p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          variable_count 𝓜 * (Finsupp.weight (relation_term_weight_2 p) J : ℝ) := by exact_mod_cast h1
      have h5 : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((variable_count 𝓜 : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isa_101 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with h_loc_24499
    set eval_fst : AnalyticCoordinateData K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h_loc_19380
    set E : (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom eval_fst fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have h_exists_135 : graded_configuration_bound I isa_101 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := hH (WittVector p A) isa_101 T Θ v h_exists_135 hP.1 hP.2.1 hP.2.2
    obtain ⟨h_le_1707, hb, he⟩ := hC (WittVector p A) isa_101 T Θ v h_exists_135 hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (map_of_real_mul w) = WittVector.map eval_fst w := fun w =>
      WittVector.ext fun j => by simp [hE, h_loc_9084, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map eval_fst (c₀ g) = isa_101 g := fun g =>
      WittVector.ext fun j => by simp [h_arg_7368, h_loc_24499, h_loc_19380, WittVector.map_coeff]
    have mul_vec_eq_zero_of_det_ne_zero : ∀ f, tr (WittVector.map eval_fst (v₀ f)) = tr (v f) := fun f =>
      truncate_eval_universal_witt (K := K) (dep := fun _ : Φ => m + 1) v f
    have determinant_product_equations_of_pos : ∀ i, tr (WittVector.map E (h_loc_903 i)) = tr (ε i) := fun i =>
      map_witt_coordinate_eval eval_fst ε i
    have dominates_ackermann_of_graded_generators : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, h_le_1707]
    have h_loc_5765 : ∀ P ∈ weighted_polynomial_submodule_1 p (fun _ : Fin s => m + 1) (AnalyticCoordinateData K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J blo_104 => ?_
      have exists_weighted_homogeneous_monic_relation : (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 blo_104)
      have h0 := hε J exists_weighted_homogeneous_monic_relation
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h_loc_7038 : ∀ x : RelationTerm (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      eval_zero_of_monomial_vanishing (K := K) ε hε
    have h_loc_18112 : ∀ P : Pol_101 (AnalyticCoordinateData K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hlo_136 : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (h_loc_7038 x)
      exact mem_nilradical.1 (hle hlo_136)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h_loc_10874 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine h_loc_18112 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have has_matrix_derivative_at_ratio : finrank_adjoin_le_card_of_galois_labels p 1 (0 : Mat_100 fun _ : Fin s => m + 1) = 0 := by simp [finrank_adjoin_le_card_of_galois_labels]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, has_matrix_derivative_at_ratio] at h
      linarith
    have h_loc_6994 : ∀ (ζ : WittCoordinateLift p Unit (Pol_101 (AnalyticCoordinateData K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AnalyticCoordinateData K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ map_of_real_mul (Sum.elim ζ h_loc_903) N).coeff j ∈ weighted_polynomial_submodule_1 p _ (AnalyticCoordinateData K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp map_of_real_mul)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ h_loc_903 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ map_of_real_mul (Sum.elim ζ h_loc_903) N)) = tr 0 :=
          MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact h_loc_5765 _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have h_loc_9023 : tr (WittVector.map E (η ())) = tr (-v gradient_eq_fderiv_sum * (eval_polynomial_mv_polynomial isa_101 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - eval_polynomial_mv_polynomial isa_101 T Θ 𝓜.W -
        eval_polynomial_mv_polynomial isa_101 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [h_loc_6994 η _ fun j hj => (hη () j hj).2.2, eval_coordinate_difference_1]
      simp only [map_mul, map_neg, map_sub, map_add, derivation_eval_nested_polynomial, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, scaled_root_bound, dominates_ackermann_of_graded_generators]
    have h_loc_14711 : tr (WittVector.map E (η' ())) = tr (-v fb * (eval_nested_mv_polynomial isa_101 (fun i => T i + ε i) 𝓜.dl -
        eval_nested_mv_polynomial isa_101 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [h_loc_6994 η' _ fun j hj => (complex_coordinates () j hj).2.2, eval_auxiliary_difference]
      simp only [map_mul, map_neg, map_sub, map_add, map_eval_nested_mv_polynomial, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, scaled_root_bound]
    have h_le_5125 : ∀ f, tr (WittVector.map E (ρ f)) = tr (lie_representation_of_adjoint_generation 𝓜 isa_101 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [h_arg_4263, map_adjoint_expression, Function.comp_def, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, scaled_root_bound, map_sub, dominates_ackermann_of_graded_generators]
    obtain ⟨scale_eq_1, v', hP', h_loc_5482⟩ := generic_witt_point_of_integral_lift 𝓜 hlift m fb gradient_eq_fderiv_sum hP hinv hb he
      (fun i => h_loc_7038 ⟨(i, 0), Nat.succ_pos m⟩) h_loc_10874 h_loc_9023 h_loc_14711
    refine ⟨scale_eq_1, v', hP', fun f => ?_⟩
    have h := h_loc_5482 f
    rw [plane_model_iff_truncate_eq] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h_le_5125]

private theorem coefficient_complexity_le_twice_height {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound g a) : coefficient_complexity_3 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem derivative_coeff_complexity_le {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g a) :
    coefficient_complexity_3 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have eva_108 : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero eva_108
    have h3 := h.1
    omega

private theorem variable_count_le_six_mul_add_six {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : ProjectiveImageCriterion γ s Φ B} (h : projective_coset_condition g 𝓜) : variable_count 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, h_le_2620, -⟩ := h
  have he : Finset.univ.sup (fun f => coefficient_complexity_3 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => coefficient_complexity_le_twice_height (h_le_2620 f)
  have hf : fixed_polynomial_degree_bound 𝓜 ≤ 2 * g + 2 := by
    have := coefficient_complexity_le_twice_height hW
    have := derivative_coeff_complexity_le hW
    have := hdl.1
    simp only [fixed_polynomial_degree_bound]
    omega
  simp only [variable_count]
  omega

private theorem lift_linear_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hG : SiegelGeneratorStep a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := hG
  have h_loc_14487 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_le_3110 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_loc_14487 b)
  have h_le_1518 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have exists_mvpolynomial_of_bivariate : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := exists_mvpolynomial_of_bivariate
    _ ≤ G g := h_loc_14487 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_le_1518
    _ ≤ G' g := exists_strip_exp_power g

theorem IntegralMatrixEstimates.integral_matrix_witness_number_field_polynomial : IntegralMatrixWitness number_field_polynomial_condition_14 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨variable_count 𝓜, (variable_count_le_six_mul_add_six hB).trans (lift_linear_lower_bound hG g),
    projective_ideal_witt_bound support_coefficient_filtration_holds intermediate_field_integrality_condition.local_taylor_congruence_1 𝓜 I hH hC⟩

end w_arith.V.CoprimeSumHypotheses
