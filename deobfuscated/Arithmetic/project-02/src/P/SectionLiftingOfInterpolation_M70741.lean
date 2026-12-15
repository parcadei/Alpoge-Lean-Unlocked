import P.CoefficientUniformizerMonomial_M45974
import P.FiniteSupportFieldCondition_M06217
import P.ExistsFiniteIterateRepresentatives_M08185
import P.FgAdjoinAndIsTranscendenceBasis_M40265
import P.ExistsFiniteFiberOffExceptionalSet_M85140

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

open Module uniform_ideal_estimate
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem generated_degree_estimate (cl : Bou_101) (co : local_expansion_and_residue_laws) {L : Type} [Field L] {S : FiniteFieldFamily L} {z : ∀ β : S.monodromy_comparison_condition, S.K β.1}
    (hz : ∀ β : S.monodromy_comparison_condition, β.2.valuation_pow_degree_le_of_total_degree_le (z β) = 1) {β : S.monodromy_comparison_condition} {e : ℕ → S.K β.1} (he : GeneratedDegreeBound (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.monodromy_comparison_condition) (i : ℕ) : residue_family_value S 1 z γ (polynomial_family_relation_of_det_bound i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [residue_family_value] using special_dimension_at_place (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [residue_family_value, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← galois_dimension_eq _ co (hz _),
      map_zero]

theorem mem_weighted_subspace (cl : Bou_101) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) {L : Type} [Field L] {S : FiniteFieldFamily L} {E : ∀ i, CartierDivisor L (S.K i)}
    (hE : ∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.FilteredRationalSection 1 E := by
  obtain ⟨-, eventually_one_le_weighted_norm_sq, ge, -⟩ := scaled_det_eq_of_mem_span.skel L S
  refine Submodule.subset_span ⟨fun i => divisor_space_mono _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, eventually_one_le_weighted_norm_sq]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.filtration_data_of_injective_cast, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.finrank_le_sum_local_contributions 1 (f γ.1 * S.gen γ) := γ.2.place_order_antitone (by rw [eventually_one_le_weighted_norm_sq, if_pos hγ, hE γ hγ]; omega)
        (γ.2.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((mem_place_ring_iff cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.place_val_eq_zero_iff cl (γ.2.place_order_antitone zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.adjoint_mem_iff.2 hβ), mul_zero]

theorem finite_field_family_of_block_diagonal (fl : witt_vector_matrix_independence_condition_1) (block_diagonal_adjoint : matrix_independence_condition) (cc : elimination_derivative_condition) (wi : witt_vector_ring) (cl : Bou_101) (scaled_det_eq_of_mem_span : GaussSumFactorizationData)
    (co : local_expansion_and_residue_laws) (la : matrix_integrality_condition_2) (definable_eq : polynomial_direction_condition_2) (is_semisimple_ad_of_commuting : integral_matrix_extension) (sg : integral_matrix_reduction) {L ι : Type} [Field L] (S : FiniteFieldFamily L)
    {f : ∀ i, S.K i} {π : ι → S.monodromy_comparison_condition} {D : Finset ι} {z : ∀ β : S.monodromy_comparison_condition, S.K β.1} {N : ℕ} (hD : valuation_classification_condition S π D)
    (hp : marked_fiber_condition S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      independent_mod_submodule L q (S.FilteredRationalSection n 0) → ((∀ x ∈ D, residue_sequence_condition_1 S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        residue_family_value S 1 z β (polynomial_family_relation_of_det_bound i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → monodromy_family_condition S n f π D z N e q τ →
      2 * τ = (integer_index_transform n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S f z β := by
  have := (S.has_100 S.pos.some).field_identity_eq
  let α : (∀ i, S.K i) → S.monodromy_comparison_condition → ℤ → L := fun g β i => β.2.exists_nonzero_coeff_expansion (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(automorphy_factor_action (α 1) (α (x * f)) + automorphy_factor_action (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := is_semisimple_ad_of_commuting L S n z fun β => (hp β).1
  choose T hT auxiliary_polynomial_substitution_1 using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, coordinate_power_transform] using h_arg_3240.split la (S.X i) n (f i) (g i)
  have exists_rational_intertwiner_of_weight_vanishing := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : finite_expansion_condition (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [monodromy_family_condition, finite_expansion_condition, hY, hT, comparison_value, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, admissible_polynomial_family_estimate⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := definable_eq L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ admissible_polynomial_family_estimate (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 x) (auxiliary_polynomial_substitution_1 (x * f)) sp
      (fun β i hi => exists_rational_intertwiner_of_weight_vanishing β i (by convert hi)) ta
    simp only [comparison_value]
    push_cast at this ⊢
    linear_combination this / 6
  have valuation_bound_polynomial_eval : ∀ β g (j : ℕ), (∀ γ i, residue_family_value S 1 z γ (polynomial_family_relation_of_det_bound i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.cont_diff_and_polynomial_of_linear_generators g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [DerivationEmbeddingInvariance.coordinate_apply_eq_c, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := principal_part_basis_operator_relation fl block_diagonal_adjoint cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (mem_weighted_subspace cl scaled_det_eq_of_mem_span (by simp) fun i =>
      (mem_place_ring_iff cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show polynomial_family_relation_of_det_bound (-l - 1).toNat = l by rw [polynomial_family_relation_of_det_bound]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (exists_generated_degree_bound _ cl co (hp β).1).elim fun e he => ⟨_, valuation_bound_polynomial_eval β _ j (generated_degree_estimate cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => valuation_bound_polynomial_eval _ _ j (he x hx j), fun v => ?_⟩ (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 x) (auxiliary_polynomial_substitution_1 (x * f)) sp
    (fun β i hi => exists_rational_intertwiner_of_weight_vanishing β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show integer_index_transform 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((mem_place_ring_iff cl).1 ((((scaled_det_eq_of_mem_span.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (scaled_det_eq_of_mem_span.skel L S).2.1, polynomial_family_relation_of_det_bound]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem residue_mul_eq_zero_of_gap_relations (cl : Bou_101) (co : local_expansion_and_residue_laws) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {X : Frame k F} {x : Place_1 k F} {z q : F} {m : ℤ} (hz : x.valuation_pow_degree_le_of_total_degree_le z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    eval_two_relation_of_algebraic_coefficients X 1 z x (polynomial_family_relation_of_det_bound 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.finite_field_subset_condition_1 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.polynomial_algebra_condition_6 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (mem_place_ring_iff cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [eval_two_relation_of_algebraic_coefficients, zpow_one]

theorem section_lifting_of_interpolation (cl : Bou_101) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) (definable_of_prime_presentations : DifferentialExactness) (co : local_expansion_and_residue_laws) (rc : integral_matrix_condition) (affine_lie_morphism_of_torsion_fixed : finsupp_linear_condition) :
    local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.filtration_data_of_injective_cast →
      (∀ y ∈ S.FilteredRationalSection 1 0, ∃ q ∈ X.R 1 0, frame_valuation X 1 b q ≤ 1 ∧ M.cusp_norm_bounds X 1 q = y) ∧
      ∃ e, GeneratedDegreeBound X 1 x (exists_common_valuation_denominator M x) e ∧ (∀ j i, M.complex_differentiable_iff_antilinear_zero X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        residue_family_value S 1 (monodromy_field_element M) β (polynomial_family_relation_of_det_bound i) (M.cusp_norm_bounds X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨map_zeta_ratio_inv_action, -, -, -, -, mab_100⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := affine_lie_morphism_of_torsion_fixed L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.FilteredRationalSection 1 0 ≤ S.FilteredRationalSection 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => divisor_space_mono _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, push_single, single_divisor_apply _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, wed_100, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (mem_place_ring_iff cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ polynomial_family_relation_of_det_bound 0 by rw [polynomial_family_relation_of_det_bound]; omega)).elim
          (fun h => (local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action 1 _ q).1 ((mem_place_ring_iff cl).1 hq P) l (by simpa [polynomial_family_relation_of_det_bound] using h))
          fun h => h ▸ residue_mul_eq_zero_of_gap_relations cl co map_zeta_ratio_inv_action hq
      · simpa [Finsupp.single_eq_of_ne c] using (mem_place_ring_iff cl).1 hq P
    exact ⟨q, hq', (finite_places_bound hM definable_of_prime_presentations ht hg le_rfl hq' 1).2 wed_100, rfl⟩
  obtain ⟨y, hy⟩ := exists_generated_degree_bound (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := generated_degree_estimate cl co (z := monodromy_field_element M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.complex_differentiable_iff_antilinear_zero X 1 i q ≤ 1 ∧ M.cusp_norm_bounds X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, eval_two_relation_of_algebraic_coefficients X 1 (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 spe_100 using ih
    obtain ⟨q, hq, wed_100, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [push_single]
      refine mem_weighted_subspace cl scaled_det_eq_of_mem_span (fun β hβ => by rw [single_divisor_apply, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have galois_valuation_estimate := fun i => mab_100 1 q (wed_100 _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (mem_place_ring_iff cl).1 hq y) (polynomial_family_relation_of_det_bound i)
    simp only [hr, sp, true_and] at galois_valuation_estimate
    have n1 : SquareCornerBounds b.1 (eval_two_relation_of_algebraic_coefficients X 1 (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound (j + 1)) q)⁻¹ (1 : L) := by
      simpa [SquareCornerBounds] using x_loc_7.valuation_inv_sub_one_lt_one b.1 (by simpa [SquareCornerBounds] using galois_valuation_estimate (j + 1))
    have c0 : eval_two_relation_of_algebraic_coefficients X 1 (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound (j + 1)) q ≠ 0 := fun h => by simp [SquareCornerBounds, h] at n1
    refine ⟨(eval_two_relation_of_algebraic_coefficients X 1 (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, eval_two_relation_of_algebraic_coefficients X 1 (exists_common_valuation_denominator M x) x (polynomial_family_relation_of_det_bound (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (divisor_space_mono X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := cusp_bounds_sum hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using cusp_norm_smul hM (galois_valuation_estimate (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := cusp_bounds_sub hM (wed_100 i) a1.1
      simpa [a2.2, a1.2, hr] using cusp_norm_smul hM n1 a2.1
    · rw [← galois_dimension_eq X co map_zeta_ratio_inv_action 1 (polynomial_family_relation_of_det_bound i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, galois_dimension_eq, spe_100 l (by simpa using hl)], galois_dimension_eq]
      rcases i with _ | i
      · simp [residue_mul_eq_zero_of_gap_relations cl co map_zeta_ratio_inv_action hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (local_order_iff_coeff_vanish X co map_zeta_ratio_inv_action 1 _ q).1 ((mem_place_ring_iff cl).1 hq x) (polynomial_family_relation_of_det_bound (i + 1)) (by rw [Finsupp.single_eq_same, polynomial_family_relation_of_det_bound]; omega),
          mul_zero]
  choose e e1 e2 spe_100 using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (spe_100 j)⟩]
  · rintro (_ | j) i
    exacts [by simp [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero], (e2 j i).1]
  · rw [← sp, ← show M.cusp_norm_bounds X 1 (e j) = _ from funext fun i => (e2 j i).2]

def integral_matrix_condition_10 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place_1 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    valued_family_condition b (frame_valuation X n b) q → (∀ x ∈ D, GeneratedDegreeBound X n x (exists_common_valuation_denominator M x) (e x) ∧ ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (e x j) ≤ 1) →
    local_approximation_condition_2 X n a D (exists_common_valuation_denominator M) N e q τ → ∃ l, SquareCornerBounds b τ l ∧
      monodromy_family_condition S n (derivation_component M a) M.sp D (monodromy_field_element M) N (fun x j => M.cusp_norm_bounds X n (e x j)) (fun j => M.cusp_norm_bounds X n (q j)) l

theorem integral_relation_of_finite_bounds : Bou_101 → DifferentialExactness → local_expansion_and_residue_laws → integral_matrix_condition_1 → prime_distribution_condition_1 → integral_matrix_condition → submodule_generation_bound_1 → matrix_integrality_property → integral_matrix_condition_10 := by
  intro cl definable_of_prime_presentations co lo partial_derivative_relations rc pow_100 cusp_norm_bounds L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aev_100 := fun i => (pow_100 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have real_coordinate : ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (q j) ≤ 1 := fun j => (finite_places_bound hM definable_of_prime_presentations ht hg hn (hq j) 1).1 ((unit_norm_and_coeff_le hon).1 j).le
  have mab_100 : ∀ x ∈ D, ∀ h, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i h ≤ 1) → (∀ y ∉ D, y.finrank_le_sum_local_contributions (-(n * X.K y)) h) → ∀ j,
      SquareCornerBounds b.1 (eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x j (exists_simple_lie_retract X n a h))
        (residue_family_value S n (monodromy_field_element M) (M.sp x) j (coordinate_power_transform S n (derivation_component M a) (M.cusp_norm_bounds X n h))) := fun x hx h wed_100 hr j => by
    rw [← show M.cusp_norm_bounds X n (exists_simple_lie_retract X n a h) = _ from funext fun i => (aev_100 i h (wed_100 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aev_100 _ h (wed_100 _)).1 (fun y hy e => ?_) j
    have h_mem_1263 : y ∉ D := fun h_mem_1263 => hy (hI.marks.1 h_mem_1263 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.rec_101 cl.algebraic_extension_condition_3)).2.1 (hI.evaluation_at_injective_places.2 y h_mem_1263) h).2 n (hr y h_mem_1263)
  have quadratic_forms_eq_sum_embeddings := fun x hx j => mab_100 x hx (q j) (real_coordinate j) fun y _ => by simpa using (mem_place_ring_iff cl).1 (hq j) y
  have tail := fun j i => cusp_bounds_sum hM (n := n) (i := i) D fun x hx => cusp_bounds_sum hM (Finset.range N) fun l _ =>
    cusp_norm_smul hM (quadratic_forms_eq_sum_embeddings x hx j (polynomial_family_relation_of_det_bound l)) ((he x hx).2 l i)
  have m768693 : ∀ j j', ∃ l : L, SquareCornerBounds b.1 (m j j') l := fun j j' => by
    refine ((partial_derivative_relations L Ω F t ht hg X b S M hM).1 _).1 (((unit_norm_and_coeff_le hon).2 (m j) j').trans ?_)
    rw [finite_places_bound hM definable_of_prime_presentations ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (cusp_bounds_sub hM (aev_100 i _ (real_coordinate j i)).1 (tail j i).1).1
  choose m' hm' using m768693
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (square_corner_bounds_sum_2 _ fun j _ => hm' j j).add (square_corner_bounds_sum_2 _ fun x hx => square_corner_bounds_sum_2 _ fun j _ =>
      (mab_100 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).fg_adjoin_and_is_transcendence_basis
        (((cusp_norm_bounds L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (square_corner_bounds_int_cast _)))
    have eva_108 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne eva_108] using (mem_place_ring_iff cl).1 ((he x hx).1 j).1 y
  · have hd := cusp_bounds_sum hM (n := n) (i := i) Finset.univ fun l _ => cusp_norm_smul hM (hm' j l) (real_coordinate l i)
    have := (cusp_norm_add hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aev_100 i _ (real_coordinate j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem span_of_differential_exactness (definable_of_prime_presentations : DifferentialExactness) (partial_derivative_relations : prime_distribution_condition_1) : local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.FilteredRationalSection n 0, ∃ q ∈ X.R n 0, frame_valuation X n b q ≤ 1 ∧ M.cusp_norm_bounds X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → valued_family_condition b (frame_valuation X n b) q →
      independent_mod_submodule L (fun j => M.cusp_norm_bounds X n (q j)) (S.FilteredRationalSection n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have map_mod_principal : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have real_coordinate : ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (q j) ≤ 1 := fun j =>
    (finite_places_bound hM definable_of_prime_presentations ht hg (by omega) (map_mod_principal j) 1).1 ((unit_norm_and_coeff_le hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, SquareCornerBounds b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    cusp_bounds_sum hM (n := n) (i := i) Finset.univ fun j _ => cusp_norm_smul hM (h j) (real_coordinate j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (square_corner_bounds_algebra_map (b := b) (l j)).plane_interpolation_bound ?_
    rw [SquareCornerBounds, map_zero, sub_zero]
    refine ((unit_norm_and_coeff_le hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (map_mod_principal l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => square_corner_bounds_algebra_map _) i
    exact (hM.ad_mul_vec_eq_zero_map i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [eventual_estimate_of_galois_measure] using ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (map_mod_principal j) (real_coordinate j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((partial_derivative_relations L Ω F t ht hg X b S M hM).1 _).1 (((unit_norm_and_coeff_le hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end w_arith.IntermediateFieldIndependence_2.Variants_1
