import P.AdjoinRatiosOfSpan_M23729
import P.GeodesicFunctionalEstimate_M55727
import P.FinitePlacesNeOne_M32105
import P.AlgebraicDependenceOfBasis_M76987

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition.HeightOnePrimes_1

open ArithmeticPolynomial_3

theorem has_value_at_prod {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [val_100 z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [residue_congr_mul z (hx i) ih.1, ih.2]⟩

theorem aeval_mem_of_integral_coeffs {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem height_parameter_estimate_1 {H FS h_arg_8853 X Sc reindexed_coordinate_locus relation_witness_compatible L ε m M₁ complex_of_rooted_direction_system C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (h_loc_10696 : 0 ≤ reindexed_coordinate_locus) (hme_102 : 0 ≤ relation_witness_compatible) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ complex_of_rooted_direction_system) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + relation_witness_compatible)) (h2 : FS ≤ h_arg_8853 + 2 * reindexed_coordinate_locus)
    (h3 : h_arg_8853 ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * complex_of_rooted_direction_system * (d + p * H + reindexed_coordinate_locus))
    (h5 : Sc ≤ s * cs * (d + reindexed_coordinate_locus)) (hκ : m * ε * M₁ * complex_of_rooted_direction_system * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * complex_of_rooted_direction_system * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := by
  have e1 : C₁ * (d + Sc + relation_witness_compatible) ≤ |C₁| * (d + Sc + relation_witness_compatible) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have spe_100 : ε * X ≤ ε * (M₁ * complex_of_rooted_direction_system * (d + p * H + reindexed_coordinate_locus)) := mul_le_mul_of_nonneg_left h4 hε
  have finite_prime_condition_of_max_valuation_diff : m * FS ≤ m * (ε * (M₁ * complex_of_rooted_direction_system * (d + p * H + reindexed_coordinate_locus)) + |C₂| * (1 + L) + 2 * reindexed_coordinate_locus) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have integral_polynomial_hypothesis_of_aux_conditions : |C₁| * Sc ≤ |C₁| * (s * cs * (d + reindexed_coordinate_locus)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have eval_zero_combination_eq_sq : m * ε * M₁ * complex_of_rooted_direction_system * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have h_loc_14860 : H ≤ 2 * (m * ε * M₁ * complex_of_rooted_direction_system * (d + reindexed_coordinate_locus) + m * |C₂| * (1 + L) + 2 * m * reindexed_coordinate_locus +
      |C₁| * (d + s * cs * (d + reindexed_coordinate_locus) + relation_witness_compatible)) := by linarith
  have hQ : 1 ≤ 1 + L + reindexed_coordinate_locus + relation_witness_compatible := by linarith
  have bracket_quadratic_form_le : d ≤ d * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := le_mul_of_one_le_right hd hQ
  have definable_formula_exists_arrays : d + reindexed_coordinate_locus ≤ (d + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := by linarith
  have f1 : m * ε * M₁ * complex_of_rooted_direction_system * (d + reindexed_coordinate_locus) ≤ m * ε * M₁ * complex_of_rooted_direction_system * ((d + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) :=
    mul_le_mul_of_nonneg_left definable_formula_exists_arrays (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have map_ring_bifiltration_exp_mul_exp : 2 * m * reindexed_coordinate_locus ≤ 2 * m * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have lie_bracket_matrix_intertwine : s * cs * (d + reindexed_coordinate_locus) ≤ s * cs * ((d + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) :=
    mul_le_mul_of_nonneg_left definable_formula_exists_arrays (by positivity)
  have bracket_eq_zero_of_fixed : |C₁| * (d + s * cs * (d + reindexed_coordinate_locus) + relation_witness_compatible) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem fac_100 {h H Y reindexed_coordinate_locus relation_witness_compatible L A C₃ p d : ℝ} (hY : Y ≤ p * H + reindexed_coordinate_locus)
    (hH : H ≤ 2 * A * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) (hh : h ≤ C₃ * (d + Y)) (h_mem_1528 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (h_loc_10696 : 0 ≤ reindexed_coordinate_locus) (hme_102 : 0 ≤ relation_witness_compatible) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := by
  have hQ : 1 ≤ 1 + L + reindexed_coordinate_locus + relation_witness_compatible := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) := mul_le_mul_of_nonneg_left hH hp
  have spe_100 : d ≤ d * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := le_mul_of_one_le_right hd hQ
  have finite_prime_condition_of_max_valuation_diff : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible) := by linarith
  have integral_polynomial_hypothesis_of_aux_conditions : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + reindexed_coordinate_locus + relation_witness_compatible)) :=
    mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff (abs_nonneg _)
  linarith

end w_arith.dyadic_derivation_condition.HeightOnePrimes_1

namespace w_arith.dyadic_derivation_condition

open HeightOnePrimes_1 ArithmeticPolynomial_3

theorem valuation_extension_11 : projective_height_bound_of_valuation_data := by
  classical
  intro frames relative_arithmetic_height h_loc_7825 archimedean_weight k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨eq_zero_of_rat_mul_integral, hg⟩ := adjoin_ratios_of_span Δ hΔ
  obtain ⟨hτ, period_pairing_add_left_1, -⟩ := relative_arithmetic_height k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, h_arg_14522, S, C₁, hD, hu, h_arg_124, h_loc_21359⟩ := h_loc_7825 k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set conjugate_field_at : Fin r → K := fun l => algebraMap k K (t l) with backward_orbit_weight_2
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have h_le_274 : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have exc_101 : ∀ l, conjugate_field_at l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases eq_zero_of_rat_mul_integral (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, h_arg_3999, h_loc_3872, ht₀, ring_hom_ext_of_surjective_mod⟩ := geodesic_functional_estimate hk t ht τ f hτ period_pairing_add_left_1 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold complement_jacobian
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (h_arg_3999 _ (h_arg_124 _ ((hu β).2 i)))
  choose successor_subspace h_mem_758 using hmem
  have blo_104 : ∀ β, ι (P.der_117 (ext (successor_subspace β))) * ∏ l, conjugate_field_at l = complement_jacobian D (u β) := fun β => by
    have e : (fun i => ι (successor_subspace β i)) = u β := funext (h_mem_758 β)
    have := (ring_hom_ext_of_surjective_mod (successor_subspace β)).2.2
    rwa [e] at this
  have h_ne_zero_685 : ∀ β j, ext (successor_subspace β) j ≠ 0 := by
    intro β j h
    rcases (ring_hom_ext_of_surjective_mod (successor_subspace β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← h_mem_758, hi, h, map_zero])
    · exact exc_101 l (by rw [backward_orbit_weight_2]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have h_loc_1625 : ∀ β, P.der_117 (ext (successor_subspace β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← blo_104 β, h, map_zero, zero_mul])
  obtain ⟨h₁, coordinate_sublattice_2, -, hS⟩ := archimedean_weight K (Fin r) conjugate_field_at (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact algebraic_over_adjoined_parameters t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => algebraic_dependence_of_basis t ht τ f hτ period_pairing_add_left_1 hg hy
  obtain ⟨h₂, theta_relations_field_condition, -, hX⟩ :=
    archimedean_weight K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (h_loc_3872 _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |theta_relations_field_condition| * p + 1)) with h_arg_3884
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |theta_relations_field_condition| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |theta_relations_field_condition| * p =
        (m * (P.M + 1) * |theta_relations_field_condition| * p) / (2 * (m * (P.M + 1) * |theta_relations_field_condition| * p + 1)) := by
      rw [h_arg_3884]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (successor_subspace β)) h_ne_zero_685 h_loc_1625 ε hε
  have h_mem_273 : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact h_le_274 _
  obtain ⟨h_arg_13225, hGE, m₁, m₂, m₃, m₄, h_loc_20820, h_loc_8124, h_loc_14531, h_arg_5579, h_arg_359, h_arg_2121, h_arg_7020, m₁₂, h_le_6469, h_arg_6731⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        h_arg_14522 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, complement_jacobian D (u β) ∈ G) ∧
        (∀ β, (complement_jacobian D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.der_117 (ext (successor_subspace β))) ∈ G) ∧
        (∀ l, conjugate_field_at l ∈ G) ∧ (∀ l, (conjugate_field_at l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval conjugate_field_at h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ h_arg_14522 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => complement_jacobian D (u β)) ∪
      (Finset.univ.image fun β => (complement_jacobian D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.der_117 (ext (successor_subspace β)))) ∪ Finset.univ.image conjugate_field_at ∪
      (Finset.univ.image fun l => (conjugate_field_at l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval conjugate_field_at h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact h_arg_124 _ ha
    · exact E.inv_mem (h_arg_124 _ ((hu _).2 _))
    · rw [← blo_104]; exact E.mul_mem (h_loc_3872 _) (E.prod_mem fun l _ => h_le_274 _)
    · rw [← blo_104]; exact E.inv_mem (E.mul_mem (h_loc_3872 _) (E.prod_mem fun l _ => h_le_274 _))
    · exact h_loc_3872 _
    · exact h_le_274 _
    · exact E.inv_mem (h_le_274 _)
    · exact h_le_274 _
    · exact E.inv_mem (aeval_mem_of_integral_coeffs E conjugate_field_at (fun l => h_le_274 _) h₁)
    · exact E.inv_mem (aeval_mem_of_integral_coeffs E gt h_mem_273 h₂)
    · exact h_loc_3872 _
    · exact h_loc_3872 _
  obtain ⟨h₃, C₃, -, hfin⟩ := archimedean_weight K (Fin p ⊕ Fin r) gt h_arg_13225 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ h_arg_13225, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |theta_relations_field_condition| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |coordinate_sublattice_2| * (d + 1) + 1)) + 1), fun F _ _ z T hd h_mem_1416 hG₀ hq hlo_168 a ha => ?_⟩
  have hA : ∀ a ∈ h_arg_13225, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have h_mem_1507 : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have h_mem_845 : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, conjugate_field_at l ∈ z.A := fun l => hA _ (h_arg_359 l)
  have h_mem_922 : ∀ l, (conjugate_field_at l)⁻¹ ∈ z.A := fun l => hA _ (h_arg_2121 l)
  have h_mem_2160 : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := h_loc_21359 F z T h_mem_1416 (fun a h => hA a (m₄ h)) hlo_168
  have h_mem_1690 : ∀ β, ι (P.der_117 (ext (successor_subspace β))) ∈ z.A := fun β => hA _ (h_arg_5579 β)
  have pairing_sub_left := number_field_family_bound (fun β => z.val (complement_jacobian D (u β)))
    (fun β => z.val (ι (P.der_117 (ext (successor_subspace β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (successor_subspace β) j))) (fun l => z.val (conjugate_field_at l))
    (fun l => specialization_bound_of_alg_size z (exc_101 l) (htA l) (h_mem_922 l))
    (fun β => specialization_bound_of_alg_size z (hu β).1 (hA _ (h_loc_8124 β)) (hA _ (h_loc_14531 β)))
    (fun β i => specialization_bound_of_alg_size z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (h_loc_20820 β i)))
    (fun β => by
      rw [← blo_104 β, residue_congr_mul z (h_mem_1690 β) (has_value_at_prod z Finset.univ conjugate_field_at htA).1,
        (has_value_at_prod z Finset.univ conjugate_field_at htA).2])
    (fun β j => by
      rcases (ring_hom_ext_of_surjective_mod (successor_subspace β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← h_mem_758, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have h_le_6571 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (h_arg_6731 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [pull_val_apply] at h_le_6571
  have height_cons_one_le_sum : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← residue_congr_mul z (hfA 0) h_mem_845, mul_inv_cancel₀ eq_zero_of_rat_mul_integral, val_100]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have h_loc_6259 : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, residue_congr_mul z (hfA _) h_mem_845, eq_div_iff (left_ne_zero_of_mul_eq_one height_cons_one_le_sum),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), height_cons_one_le_sum, mul_one]
    rw [h_loc_6259, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set reindexed_coordinate_locus := ∑ l, logHeight₁ (z.val (conjugate_field_at l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + reindexed_coordinate_locus := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have h_mem_1528 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_loc_10696 : 0 ≤ reindexed_coordinate_locus := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_le_6741 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |theta_relations_field_condition| * (d + p * H + reindexed_coordinate_locus) := by
    refine (log_height_le_sum_log_height _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |theta_relations_field_condition| * (d + p * H + reindexed_coordinate_locus) := fun i => by
      have := hX F z h_mem_2160 (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (h_le_6469 i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_le_6888 : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |coordinate_sublattice_2| * (d + reindexed_coordinate_locus) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |coordinate_sublattice_2| * (d + reindexed_coordinate_locus) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (h_arg_7020 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h_lt_325 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := height_parameter_estimate_1 (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_loc_10696
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_lt_325 hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg theta_relations_field_condition) (abs_nonneg coordinate_sublattice_2) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH pairing_sub_left
    h_le_6571 h_le_6741 h_le_6888 hκ
  have period_pairing_add_left_1 := hfin F z h_mem_2160 h_mem_1507 a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at period_pairing_add_left_1
  have := fac_100 hY habs period_pairing_add_left_1 h_mem_1528 (Nat.cast_nonneg p) (Nat.cast_nonneg d) h_loc_10696
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_lt_325
  convert this using 1

end w_arith.dyadic_derivation_condition
