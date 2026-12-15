import P.AffineRelationSystem_M41489
import P.FgAdjoinAndIsTranscendenceBasis_M65629
import P.ExistsBoundedAnnihilatorOfAeval_M05746
import P.AlgebraicIndependentOfAdjoinEqTop_M02007

set_option autoImplicit false
namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P ValuedPolynomialAlgebra.P.ValuedIntermediatePolynomial
variable [lie_coordinate_transform]
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1
open Fintype (card)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
noncomputable section
namespace ValuedIntermediatePolynomial
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem analytic_domain_data_mono {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : AnalyticDomainData k g y a) (l : g ≤ g') : AnalyticDomainData k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem analytic_domain_data_of_injective {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : AnalyticDomainData k g y a) : AnalyticDomainData k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (exists_nonzero_specialized_relation i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem analytic_data_of_algebraic_size [CharZero L] {y : τ → L} {a : L} (h : Alg_102 g y a) : AnalyticDomainData ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem analytic_domain_data_aeval (al : alg_of_size_of_invariant_siegel_quot) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : valuation_tuple_relation ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : AnalyticDomainData ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := exi_101 d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : OrthogonalMatrixSplitting M κ δ} (R : SplittingSizeWitness D k j G U) [Algebra R.Ω L]
theorem exists_generic_point_of_prime {x : τ → Fin (M + 1) → L} (h : compatible_level_coordinates R.I κ x) (i : τ) (n : ℕ) (H : OrthogonalTripotentDecomposition M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.exists_iterate_stable_prime_subset R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (OrthogonalTripotentDecomposition M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : OrthogonalTripotentDecomposition M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [DifferentialGeneratingSystem.N.eval2_smul_of_is_homogeneous p, DifferentialGeneratingSystem.N.polynomial_intertwine_of_linear, z, map_zero, mul_zero]
  refine prime_ideal_dimension_comparison R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem complex_differentiable_iff_antilinear_zero {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.exists_homogeneous_of_bounded_polynomial (R.β ∘ c))) ≤ sup_coordinate_valuation O x ^ e := (base_change_evaluation (R.β ∘ c) x).symm ▸ valuation_le_sup_coordinate_pow O (fun _ => h _) x
omit [Algebra R.Ω L] in
def pro_100 : ValuedFieldExtensions_3.S.Inv_100 ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.exists_iterate_stable_prime_subset, R.dim, fun i => C.exists_homogeneous_of_bounded_polynomial (R.β ∘ R.f i),
  fun _ => homogeneous_of_coeff_family _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => complex_differentiable_iff_antilinear_zero R O hO _ x) ?_
    rcases eq_or_ne (sup_coordinate_valuation O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine RationalUltrascale.map_sup_coordinate_valuation_le O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.exists_homogeneous_of_bounded_polynomial (R.β ∘ R.c i l) * C.exists_homogeneous_of_bounded_polynomial (R.β ∘ R.f l)) = 0 := hx (R.polynomial_condition_of_trace i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (complex_differentiable_iff_antilinear_zero R O hO _ x) (RationalUltrascale.valuation_le_sup_coordinate O (cont_diff_at_complex_linear_apply (fun i => C.exists_homogeneous_of_bounded_polynomial (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (sup_coordinate_valuation O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply (pro_100 R).F)^[ν] (x i)) ^ w) = (sup_coordinate_valuation · (optional_place_transition R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [sup_coordinate_valuation_prod_bound, show cont_diff_at_complex_linear_apply (pro_100 R).F = fun (x : Fin (M + 1) → L) l => finite_of_separating_valuations ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => base_change_evaluation _ x]
  rfl
omit [Algebra R.Ω L] in
def SubexponentialWeightedAction {r : ℕ} (P : Fin r → OrthogonalTripotentDecomposition M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n Isr_100 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), SeparatingLiftFamily ℚ Isr_100 y →
    compatible_level_coordinates R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap Isr_100 (η * (C.map (algebraMap R.Ω L) *ᵥ exists_ring_model_of_product_independence P x) J) (δ ^ ν) (sup_coordinate_valuation · (optional_place_transition R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → OrthogonalTripotentDecomposition M R.Ω}
theorem homogeneous_relations_change_basis {N N' : OrthogonalTripotentDecomposition M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : SubexponentialWeightedAction R P w m ν) : SubexponentialWeightedAction R Q w m ν := by
  obtain ⟨C, bounded_relation_complexity_of_projection, f⟩ := f
  refine ⟨C * first_factor_relation_of_product m B, by rw [det_mul]; exact mul_ne_zero bounded_relation_complexity_of_projection (det_ne_zero_of_det_ne_zero d), fun L _ _ _ _ n₀ Isr_100 y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ Isr_100 y x c i u
  have summand_witt_lift : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => finite_place_chordal_distance_properties.aeval_mem_of_integral_coeffs _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (exists_generic_point_of_prime R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (summand_witt_lift s N) (summand_witt_lift s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (exists_generic_point_of_prime R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := scaled_matrix_product_expansion (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (EquivariantDomainMap Isr_100 · _ _) this).mpr (f J)
theorem tendsto_of_flat_valuation_transfer (al : alg_of_size_of_invariant_siegel_quot) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (l1 : M + δ ≤ k) (exists_square_decomposition_of_quartic : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : SubexponentialWeightedAction R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → OrthogonalTripotentDecomposition M R.Ω),
      compatible_level_coordinates R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, bounded_relation_complexity_of_projection, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.homogeneous_system_of_integral_extension 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (is_transcendence_basis_sum_elim R.top R.pro_100.1 (fun l => (analytic_data_of_algebraic_size (R.pro_100.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, mixed_anticommutator_eq_scaled_delta⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have h_le_4472 : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, mixed_anticommutator_eq_scaled_delta]
    cases ε a
    exacts [v _, u _]
  have summand_witt_lift : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose Isr_100 hD using fun a => finite_place_chordal_distance_properties.weighted_submodule_valuation_condition t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n Isr_100 y x ⟨t1, hD⟩ i (h_le_4472 (· ∈ adjoin R.Ω (Set.range x.uncurry)) (summand_witt_lift 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have mul_vec_eq_zero_of_det_ne_zero : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => AlgebraicCoordinates.P.adjoint_relation_of_comparison
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (period_uniformization_trans (u 1 _ (by omega)) (u 1 _ (by omega)))
  have power_growth_estimate_of_le_pow : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := sum_sub_add_eq_card_mul exists_least_finite_coeff_set exists_least_finite_coeff_set
  have polynomial_bound_by_sixth_power : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := card_prod_le_succ (normalized_inverse_option exists_least_finite_coeff_set) (u 1 _ (by simp; omega))
  have eight_mul_sq_le_add_three_cube : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := period_uniformization_trans (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (tensor_sum_mem_of_mul_left (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (period_uniformization_trans (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → valuation_tuple_relation ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (le_iterate 3 j).trans l
    refine ⟨t1.1, (period_uniformization_trans n1 power_growth_estimate_of_le_pow).trans l, fun b => analytic_domain_data_of_injective ε.symm ε.symm.injective mixed_anticommutator_eq_scaled_delta ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := analytic_data_of_algebraic_size (R.pro_100.2.2 b)
      obtain ⟨q, n', d', e'⟩ := ValuedPolynomialAlgebra.ValuedIntermediatePolynomial.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact analytic_domain_data_of_injective (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact analytic_domain_data_mono (analytic_data_of_algebraic_size (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : valuation_tuple_relation ℚ (T 8 (T 3 j)) y (optional_place_transition R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (period_uniformization_trans n1 ((Fintype.card_fin _).trans_le polynomial_bound_by_sixth_power)).trans (le_iterate _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := derivation_eq_on_transcendence_basis (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := analytic_domain_data_aeval al (F _ le_rfl) (u 3 1 (by omega)) (d.trans eight_mul_sq_le_add_three_cube)
    rw [e] at this
    rw [Function.comp_apply, optional_place_transition, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := weierstrass_invariants_and_torsion_mem ℚ L n Isr_100 y ⟨t1, hD⟩ _ _ _ _ _ (F _ (le_iterate _ _)) F' (Set.range_subset_iff.2
    (h_le_4472 (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [finite_place_chordal_distance_properties.sup_coordinate_valuation_equiv] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ exists_ring_model_of_product_independence P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => finite_place_chordal_distance_properties.aeval_mem_of_integral_coeffs _ (summand_witt_lift s) (P (T s))))
  choose p dp f670928 using fun u => k _ (mem_102 R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have mixed_sum_le_cube : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (growth_comp_le (k := 12) (growth_comp_le (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => exists_homogeneous_specialization R.β (x1 0) ((dp u).trans mixed_sum_le_cube)
  obtain ⟨C', h_arg_6908, e⟩ := bounded_doubled_coordinates bounded_relation_complexity_of_projection fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, h_arg_6908, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← f670928, mul_assoc, ← e]
  rfl
end ValuedIntermediatePolynomial
open ValuedIntermediatePolynomial

theorem inner_pow_adjoint (ne : affine_relation_valuation_condition) (al : alg_of_size_of_invariant_siegel_quot) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) : even_theta_number_field_witnesses := fun M κ δ k j G U D R l1 exists_square_decomposition_of_quartic => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : SplitLieQuotient R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, SubexponentialWeightedAction R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (pro_100 R) R.t (fun i l => C.exists_homogeneous_of_bounded_polynomial (R.β ∘ R.c i l)) fun i => ⟨R.polynomial_condition_of_trace i, fun _ => homogeneous_of_coeff_family _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n Isr_100 y x c i u => ?_⟩⟩
    rw [← ValuedIntermediatePolynomial.wt]
    exact h.2 L n Isr_100 y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, bounded_relation_complexity_of_projection, p⟩ := tendsto_of_flat_valuation_transfer R al weierstrass_invariants_and_torsion_mem l1 exists_square_decomposition_of_quartic (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, complexity_select_option, N, n, N', n', hN, hN', b⟩ := swap (exists_generic_point_of_prime R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 bounded_relation_complexity_of_projection
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (lie_102 (hom a) (ind a))).trans (pow_le_double_pow (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (period_uniformization_trans le_rfl AlgebraicCoordinates.P.adjoint_relation_of_comparison)) exists_least_finite_coeff_set)
  have d : T 43 j + 1 ≤ T 50 j := box_integer_coordinates (period_uniformization_trans le_rfl AlgebraicCoordinates.P.adjoint_relation_of_comparison)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, box_integer_coordinates (period_uniformization_trans (period_uniformization_trans (box_integer_coordinates le_rfl) (c 0)) (box_integer_coordinates (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    complexity_select_option, fun a m ν => let ⟨_, d, e⟩ := b a; homogeneous_relations_change_basis R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := complexity_select_option l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end AlgebraicCoordinates.P
