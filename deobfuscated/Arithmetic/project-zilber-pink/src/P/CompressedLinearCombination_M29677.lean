import P.EvalComplexityBound_M67650

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix NumberField
open E (Equ_100)
open W (valuative_differential_condition bounded_presentation_embedding)
open polynomial_differentiation_condition_1 (com_124)

def trace_decomposition_and_discriminant_integrality : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : IsHypersurfacePresentation) (ε : transform_compatible D.n F), valuative_differential_condition D → ε ∈ exists_common_valuation_denominator D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ exists_common_valuation_denominator D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : IsHypersurfacePresentation) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → transform_compatible D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (valuative_differential_condition D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ bounded_presentation_embedding D D₁ (finite_type_countable_fibre_relations ℚ ι) 1 (scaled_mul_mem_filtration D₁.L ℤ).det.natAbs ∧
      (scaled_mul_mem_filtration D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.matrix_sequence_congruence D, ∃ ω' ∈ W.matrix_sequence_congruence D₁, finite_type_countable_fibre_relations ℚ ι * ω = ω' * finite_type_countable_fibre_relations ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.matrix_sequence_congruence D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * finite_type_countable_fibre_relations F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ exists_common_valuation_denominator D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    scaled_mul_mem_filtration D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * scaled_mul_mem_filtration D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (scaled_mul_mem_filtration D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem compressed_linear_combination {T : transform_compatible n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem integral_form_similarity_bound {T : transform_compatible n K} {S : transform_compatible m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : transform_compatible m K} {B B' : transform_compatible n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := compressed_linear_combination h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem matrix_valuation_of_dvd {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : inv_smul_labelled_row_array d A) : inv_smul_labelled_row_array q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem matrix_valuation_of_integral_multiple {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : inv_smul_labelled_row_array d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem matrix_valuation_det_bound {L : IntegralLieBracket n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (scaled_mul_mem_filtration L ℂ * A) i j)) :
    inv_smul_labelled_row_array ((scaled_mul_mem_filtration L ℤ).det * d).natAbs A := matrix_valuation_of_integral_multiple fun i j => by
  have : (scaled_mul_mem_filtration L ℂ).adjugate * (scaled_mul_mem_filtration L ℂ * A) = (((scaled_mul_mem_filtration L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← map_scaled_filtration (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem denominator_matrices_commute [CharZero K] (D : IsHypersurfacePresentation) {X Y : transform_compatible D.n K} (h : X ∈ exists_common_valuation_denominator D.L K) (h' : Y ∈ exists_common_valuation_denominator D.L K) : X * Y = Y * X :=
  matrix_ext_of_eval_eq fun x => finite_scale_index.L.ad_injective_1 D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, transport_operator_add h, transport_operator_add h' x, h' x, transport_operator_add h', h' (X *ᵥ x), transport_operator_add h, mul_assoc])
theorem map_ad_intertwiner {K' : Type} [Field K'] (f : K →+* K') {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  polynomial_expression_bound_map_of_monomials _ (by simp [finite_scale_index.L.ad_zero_2]) (fun x y p q => by
    rw [mulVec_add, finite_scale_index.L.ad_add_3, finite_scale_index.L.ad_add_3, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, ← valuation_eq_one_of_mem_inv f, ← aeval_preserves_congruence, ← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, ← local_number_field_estimate, ← local_number_field_estimate, h]
end

theorem field_bound_of_height_and_matrix (hA : SiegelGeometry.F.zilber_pink_height_bound_13) (hB : trace_decomposition_and_discriminant_integrality) : scaled_presentation_condition := by
  classical
  refine fun D h_loc_14320 f => ⟨((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf exists_matrix_lift_1 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : transform_compatible D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, exists_matrix_lift_1 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, eval_eq_zero_of_aeval_eq_zero_of_indep, dt, ci⟩, one, e1, e2, lie_hom_of_commutator, om, kl, exi_145⟩ := hB F D ε h_loc_14320
    (fun y => matrix_map_injective (algebraMap F ℂ) (by rw [local_number_field_estimate, local_number_field_estimate, valuation_bound_of_canonical_data, hε])) (matrix_map_injective (algebraMap F ℂ) (by rw [local_number_field_estimate, id])) (fun z => ε0 (by rw [z, local_matrix_mul_vec_mem]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (valuation_compatible_homogeneous (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← local_number_field_estimate] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_map_injective (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have shifted_commutator_sandwich_eq_zero : (scaled_mul_mem_filtration D₁.L ℂ).det ≠ 0 := finite_scale_index.L.killing_det_ne_zero D₁.mem
  obtain ⟨J, h_loc_25182, h_loc_17283⟩ : ∃ J, matrix_defined_over_coordinates F J ∧ scaled_mul_mem_filtration D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * scaled_mul_mem_filtration D.L ℂ :=
    ⟨((scaled_mul_mem_filtration D₁.L F)⁻¹ * (Pᵀ * scaled_mul_mem_filtration D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← map_scaled_filtration (algebraMap F ℂ), ← local_number_field_estimate, mul_nonsing_inv_cancel_left _ _ (finite_scale_index.L.killing_det_ne_zero D₁.mem).isUnit, local_number_field_estimate, map_scaled_filtration]; rfl⟩
  have h_loc_9411 : matrix_defined_over_coordinates F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := compressed_linear_combination shifted_commutator_sandwich_eq_zero <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← map_scaled_filtration (x τ), ← local_number_field_estimate, ← Matrix.mul_assoc, h_loc_17283, ← map_scaled_filtration (algebraMap F ℂ), ← transpose_map, ← local_number_field_estimate, ← local_number_field_estimate]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : InvariantTensorStabilizer) : ∃! τ, τ ∈ Finset.univ.image x ∧ characters_agree_on_domain F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have lift_residue_coordinates_2 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (scaled_mul_mem_filtration D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← map_scaled_filtration (algebraMap F ℂ), ← local_number_field_estimate, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (exi_145 i k).map (algebraMap F ℂ).toIntAlgHom
  have number_field_measure_constant (z) (m : z ∈ F) : ∃ ω ∈ exists_common_valuation_denominator D₁.L ℚ, P.map (algebraMap F ℂ) * com_124 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show com_124 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← local_number_field_estimate, h.2]; rfl⟩
  replace lie_hom_of_commutator := map_ad_intertwiner (algebraMap F ℂ) lie_hom_of_commutator
  replace e1 := (local_number_field_estimate (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * finite_type_countable_fibre_relations ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, local_number_field_estimate]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have map_mul_epsilon_eq : J * ε' = J := (integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (transpose_mul_eq_form_mul hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (lie_hom_of_commutator y) ((finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad y).trans (mul_neg _ _).symm) ((finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad _).trans (mul_neg _ _).symm)
  have or (σ : InvariantTensorStabilizer) (n : ¬ characters_agree_on_domain F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := number_field_measure_constant z m
    have p : com_124 ω * J = z • J := by
      simpa using integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (A := com_124 ω) (A' := com_124 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (transpose_mul_eq_form_mul (valuation_compatible_homogeneous (Rat.castHom ℂ) c)) (by simp)
    have p' : com_124 ω * J.map σ = σ z • J.map σ := by
      rw [← complexify_map_aut σ, ← local_number_field_estimate, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have sec_103 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * finite_type_countable_fibre_relations ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [local_number_field_estimate, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', characters_agree_symm e⟩), Matrix.zero_mul], ← map_eq_of_agree_on_coordinates (matrix_condition_mul_3 h_loc_25182 h_loc_9411) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, map_mul_epsilon_eq] at this
  have eval_complexity_bound : J * J' ∈ exists_common_valuation_denominator D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, lie_hom_of_commutator, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have tensor_valuation_bound : J * J' * J = J := by rw [Matrix.mul_assoc, sec_103, map_mul_epsilon_eq]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [lie_hom_of_commutator, mulVec_mulVec, sec_103, transport_operator_add hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, sec_103, transport_operator_add hε, ← Matrix.mul_assoc, map_mul_epsilon_eq]
  have z0 (D : IsHypersurfacePresentation) : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => finite_scale_index.L.killing_det_ne_zero (R := ℚ) D.mem
    ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (scaled_mul_mem_filtration D₁.L ℤ).det.natAbs * ((discr F).natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨sec_103, map_mul_epsilon_eq, e1, by rw [Matrix.mul_assoc, e2, map_mul_epsilon_eq], eval_complexity_bound, fun ω c => ?_, fun y => ?_⟩, h_loc_25182, h_loc_9411,
      matrix_valuation_of_dvd ?_ (matrix_valuation_det_bound (L := D₁.L) (d := discr F) fun i j => ?_), matrix_valuation_of_dvd ?_ (matrix_valuation_det_bound lift_residue_coordinates_2), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (scaled_mul_mem_filtration D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← tensor_valuation_bound, ← Matrix.mul_assoc, denominator_matrices_commute D₁ c eval_complexity_bound, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, map_mul_epsilon_eq]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← transport_operator_add eval_complexity_bound, mulVec_mulVec, tensor_valuation_bound]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_loc_17283, ← finite_scale_index.L.scaled_mul_mem_filtration_transpose, ← transpose_mul]; exact lift_residue_coordinates_2 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end finite_scale_index.finitary_prime_condition.Adj_101
