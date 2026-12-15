import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace Sym_100.MatrixTopology_1
open Matrix differential_continuity_condition Sym_100.B
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 complex_of_rooted_direction_system derivation_residue_set PlaceSpecialization coefficientNorm_1 exponential_coordinate_list)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations)

lemma con_100 {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {E : Set (X × V)} (cl : IsClosed E) (cont_diff_at_smul_fderiv_apply : ∀ x v (s : ℝ), (x, v) ∈ E → (x, s • v) ∈ E) {x₀ : X}
    (h : ∀ v, (x₀, v) ∈ E → v = 0) : ∀ᶠ x in nhds x₀, ∀ v, (x, v) ∈ E → v = 0 :=
  ((isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x v => (x, v) ∉ E)
    fun v wed_100 => cl.isOpen_compl.mem_nhds fun e => Metric.ne_of_mem_sphere wed_100 one_ne_zero (h v e)).mono
      fun x hx v e => by_contra fun v0 =>
        hx _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) v0)) (cont_diff_at_smul_fderiv_apply x v _ e)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped MatrixOrder in
lemma weight_orthogonality_symm {S Z : Matrix κ κ ℝ} (p : S.PosDef) (s : Zᵀ * S = S * Z) (t : (Z * Z).trace = 0) : Z = 0 := by
  obtain ⟨y, hy, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp p.isStrictlyPositive
  obtain ⟨v, a, b⟩ := isUnit_iff_exists.1 hy
  have c : vᵀ * yᵀ = 1 := by rw [← transpose_mul, a, transpose_one]
  change Zᵀ * (yᵀ * y) = yᵀ * y * Z at s
  have e : (y * Z * v)ᴴ = y * Z * v :=
    calc (y * Z * v)ᴴ = vᵀ * (Zᵀ * (yᵀ * y)) * v := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
          simp only [mul_assoc, a, mul_one]
      _ = _ := by rw [s, ← mul_assoc, ← mul_assoc, c, one_mul]
  have z : y * Z * v = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [e, show y * Z * v * (y * Z * v) = y * (Z * (v * y) * Z) * v by simp only [mul_assoc], trace_mul_cycle, b,
      one_mul, mul_one, t])
  calc Z = v * y * Z * (v * y) := by rw [b, one_mul, mul_one]
    _ = v * (y * Z * v) * y := by simp only [mul_assoc]
    _ = 0 := by rw [z, mul_zero, zero_mul]

def exists_integral_commutator_expansion (Y A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * A - A * Y
def exists_bounded_rational_witness (Y Z A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * Z * A - A * (Y * Z) + (3 : ℝ) • (Y * A * Z - Z * A * Y)

lemma iterated_commutator_identity (Y A : Matrix κ κ ℝ) : exists_bounded_rational_witness Y (Y * Y + 1) A = exists_integral_commutator_expansion Y (exists_integral_commutator_expansion Y (exists_integral_commutator_expansion Y A)) + (4 : ℝ) • exists_integral_commutator_expansion Y A := by
  simp only [exists_bounded_rational_witness, exists_integral_commutator_expansion, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
  module

lemma rational_witness_smul (Y Z A : Matrix κ κ ℝ) (s : ℝ) : exists_bounded_rational_witness Y (s • Z) A = s • exists_bounded_rational_witness Y Z A := by
  simp only [exists_bounded_rational_witness, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma product_commutes_of_vanishing {Y Z A : Matrix κ κ ℝ} (h : Y * Y = -1) (c : Y * Z = Z * Y) (e : exists_bounded_rational_witness Y Z A = 0) :
    Y * Z * A = A * (Y * Z) := by
  have e1 : Y * (Y * Z * A - A * (Y * Z)) * Y = Y * A * Z - Z * A * Y :=
    calc _ = Y * Y * Z * A * Y - Y * A * Y * (Z * Y) := by noncomm_ring
      _ = Y * Y * Z * A * Y - Y * A * (Y * Y) * Z := by rw [← c]; noncomm_ring
      _ = _ := by rw [h]; noncomm_ring
  have e2 : Y * (Y * A * Z - Z * A * Y) * Y = Y * Z * A - A * (Y * Z) :=
    calc _ = Y * Y * A * (Z * Y) - Y * Z * A * (Y * Y) := by noncomm_ring
      _ = _ := by rw [h, ← c]; noncomm_ring
  have spe_100 := congrArg (fun M => Y * M * Y) e
  simp only [exists_bounded_rational_witness, mul_zero, zero_mul] at e spe_100
  rw [mul_add, add_mul, e1, Matrix.mul_smul, Matrix.smul_mul, e2] at spe_100
  refine sub_eq_zero.1 ?_
  generalize Y * Z * A - A * (Y * Z) = a at *
  generalize Y * A * Z - Z * A * Y = b at *
  calc a = (1 / 8 : ℝ) • ((3 : ℝ) • (b + (3 : ℝ) • a) - (a + (3 : ℝ) • b)) := by module
    _ = 0 := by rw [e, spe_100, smul_zero, sub_zero, smul_zero]

theorem continuous_symplectic_family_aux {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {Y : X → Matrix κ κ ℝ} (weierstrass_coordinate_data : Continuous Y)
    {W : Matrix κ κ ℝ} (tez_100 : Wᵀ = -W) (twm_100 : IsUnit W) (sp : ∀ x, (Y x)ᵀ * W + W * Y x = 0) (𝒜 : Set (Matrix κ κ ℝ))
    (mem : ∀ x, Y x ∈ 𝒜) (eventually_cubic_difference_relation : ∀ x, ∀ A ∈ 𝒜, exists_integral_commutator_expansion (Y x) (exists_integral_commutator_expansion (Y x) (exists_integral_commutator_expansion (Y x) A)) + (4 : ℝ) • exists_integral_commutator_expansion (Y x) A = 0)
    (tr : ∀ C, (∀ A ∈ 𝒜, C * A = A * C) → ∀ x y, (C * Y x).trace = (C * Y y).trace)
    {x₁ : X} (h1 : Y x₁ * Y x₁ = -1) (h2 : (-(W * Y x₁)).PosDef) (x : X) :
    Y x * Y x = -1 ∧ (-(W * Y x)).PosDef := by
  have h_exists_141 : ∀ x, (Y x)ᵀ * W = -(W * Y x) := fun x => eq_neg_of_add_eq_zero_left (sp x)
  have auxiliary_polynomial_substitution_1 : ∀ x, (-(W * Y x))ᵀ = -(W * Y x) := fun x => by
    rw [transpose_neg, transpose_mul, tez_100, mul_neg, neg_neg, h_exists_141]
  have un : ∀ x, Y x * Y x = -1 → IsUnit (Y x) := fun x h =>
    isUnit_iff_exists.2 ⟨-Y x, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩
  have pd : ∀ x, Y x * Y x = -1 → (∀ v, 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v) → (-(W * Y x)).PosDef := fun x h p =>
    (PosSemidef.of_dotProduct_mulVec_nonneg (auxiliary_polynomial_substitution_1 x) p).posDef_iff_isUnit.2 (twm_100.mul (un x h)).neg
  have cS : Continuous fun x => -(W * Y x) := (continuous_const.matrix_mul weierstrass_coordinate_data).neg
  have k : IsClopen ({x | Y x * Y x = -1} ∩ ⋂ v, {x | 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v}) := by
    refine ⟨(isClosed_eq (weierstrass_coordinate_data.matrix_mul weierstrass_coordinate_data) continuous_const).inter (isClosed_iInter fun v => isClosed_le
      continuous_const (continuous_const.dotProduct (cS.matrix_mulVec continuous_const))),
      isOpen_iff_mem_nhds.2 fun x₀ ⟨a, b⟩ => ?_⟩
    have a : Y x₀ * Y x₀ = -1 := a
    have p := pd x₀ a (Set.mem_iInter.1 b)
    have c1 : Continuous fun q : X × (κ → κ → ℝ) => Y q.1 := weierstrass_coordinate_data.comp continuous_fst
    have c2 : Continuous fun q : X × (κ → κ → ℝ) => of q.2 := continuous_snd
    have decode_assignment := con_100 (V := κ → ℝ) (E := {q | q.2 ⬝ᵥ (-(W * Y q.1)) *ᵥ q.2 ≤ 0})
      (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
      (fun x v s h => by
        change (s • v) ⬝ᵥ (-(W * Y x)) *ᵥ (s • v) ≤ 0
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h) (x₀ := x₀)
      fun v h => by_contra fun v0 => (p.dotProduct_mulVec_pos v0).not_ge h
    have E2 := con_100 (V := κ → κ → ℝ) (E := ((⋂ A ∈ 𝒜, {q | exists_bounded_rational_witness (Y q.1) (of q.2) A = 0}) ∩
        {q | Y q.1 * of q.2 = of q.2 * Y q.1}) ∩ ({q | (of q.2)ᵀ * W = W * of q.2} ∩
        ⋂ C ∈ {C | ∀ A ∈ 𝒜, C * A = A * C}, {q | (C * of q.2 * adjugate (Y q.1 + Y x₀)).trace = 0}))
      (((isClosed_biInter fun A _ => isClosed_eq ((((c1.matrix_mul c2).matrix_mul continuous_const).sub
          (continuous_const.matrix_mul (c1.matrix_mul c2))).add ((((c1.matrix_mul continuous_const).matrix_mul c2).sub
          ((c2.matrix_mul continuous_const).matrix_mul c1)).const_smul (3 : ℝ))) continuous_const).inter
        (isClosed_eq (c1.matrix_mul c2) (c2.matrix_mul c1))).inter
        ((isClosed_eq (c2.matrix_transpose.matrix_mul continuous_const) (continuous_const.matrix_mul c2)).inter
        (isClosed_biInter fun C _ => isClosed_eq ((continuous_const.matrix_mul c2).matrix_mul
          (c1.add continuous_const).matrix_adjugate).matrix_trace continuous_const)))
      (fun x v s ⟨⟨ist_101, ite_101⟩, ite_102, fou_104⟩ => by
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, ← smul_of] at ist_101 ite_101 ite_102 fou_104 ⊢
        refine ⟨⟨fun A h => by rw [rational_witness_smul, ist_101 A h, smul_zero], by rw [Matrix.mul_smul, Matrix.smul_mul, ite_101]⟩,
          by rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ite_102], fun C h => ?_⟩
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, fou_104 C h, smul_zero]) (x₀ := x₀)
      fun v ⟨⟨ist_101, ite_101⟩, ite_102, fou_104⟩ => by
        simp only [Set.mem_iInter, Set.mem_setOf_eq] at ist_101 ite_101 ite_102 fou_104
        change of v = 0
        generalize of v = Z at *
        refine weight_orthogonality_symm p (by rw [mul_neg, ← mul_assoc, ite_102, mul_assoc, ← ite_101, neg_mul, mul_assoc]) ?_
        have := fou_104 ((Y x₀ + Y x₀) * Z) fun A h => by rw [add_mul, add_mul, mul_add, product_commutes_of_vanishing a ite_101 (ist_101 A h)]
        rw [mul_assoc (Y x₀ + Y x₀), trace_mul_cycle, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
          ← two_smul ℝ, det_smul] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ two_ne_zero)
          ((isUnit_iff_isUnit_det _).1 (un x₀ a)).ne_zero)
    filter_upwards [decode_assignment, E2] with x e1 e2
    refine ⟨eq_neg_of_add_eq_zero_left (e2 (of.symm (Y x * Y x + 1)) ?_), Set.mem_iInter.2 fun v => ?_⟩
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, Equiv.apply_symm_apply]
      refine ⟨⟨fun A h => by rw [iterated_commutator_identity, eventually_cubic_difference_relation x A h], by noncomm_ring⟩, ?_, fun C h => ?_⟩
      · rw [transpose_add, transpose_mul, transpose_one, add_mul, mul_assoc, h_exists_141, mul_neg, ← mul_assoc, h_exists_141]
        noncomm_ring
      · have c : C * (Y x + Y x₀) = (Y x + Y x₀) * C := by rw [mul_add, add_mul, h _ (mem x), h _ (mem x₀)]
        have z : Y x * Y x + 1 = Y x * (Y x + Y x₀) - (Y x + Y x₀) * Y x₀ := by rw [add_mul, a]; noncomm_ring
        rw [z]
        generalize Y x + Y x₀ = G at *
        rw [mul_sub, sub_mul, trace_sub, ← mul_assoc C G, c, mul_assoc G, trace_mul_cycle G, adjugate_mul, ← mul_assoc C,
          mul_assoc _ G, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, trace_smul, trace_smul,
          tr C h x x₀, sub_self]
    · change 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v
      rcases le_total 0 (v ⬝ᵥ (-(W * Y x)) *ᵥ v) with h | h
      · exact h
      · rw [e1 v h, zero_dotProduct]
  have := (k.eq_univ ⟨x₁, h1, Set.mem_iInter.2 fun v => h2.posSemidef.dotProduct_mulVec_nonneg v⟩).ge (Set.mem_univ x)
  exact ⟨this.1, pd x this.1 (Set.mem_iInter.1 this.2)⟩
end

variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

lemma exists_cone_preimage {Y : upper_half_plane_relation g ℝ} (h1 : Y * Y = -1) (h : (-(J (Fin g) ℝ * Y)).PosDef) : ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = Y := by
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s, Y = fromBlocks p q r s := ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [show -(J (Fin g) ℝ * fromBlocks p q r s) = fromBlocks r s (-p) (-q) by
    simp [J, fromBlocks_multiply, fromBlocks_neg]] at h
  have pr : r.PosDef := h.submatrix Sum.inl_injective
  have auxiliary_polynomial_substitution_1 : (fromBlocks r s (-p) (-q))ᵀ = fromBlocks r s (-p) (-q) := h.1
  rw [fromBlocks_transpose, fromBlocks_inj] at auxiliary_polynomial_substitution_1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h1
  obtain ⟨a, -, b, -⟩ := h1
  obtain ⟨sr, rfl, -⟩ := auxiliary_polynomial_substitution_1
  have u := (isUnit_iff_isUnit_det _).1 pr.isUnit
  have b' : r * p = pᵀ * r := by rw [transpose_neg, neg_mul, add_neg_eq_zero] at b; exact b
  have s1 : (r⁻¹)ᵀ = r⁻¹ := by rw [transpose_nonsing_inv, sr]
  have e1 : r * (p * r⁻¹) = pᵀ := by rw [← mul_assoc, b', mul_nonsing_inv_cancel_right _ _ u]
  have s2 : (p * r⁻¹)ᵀ = p * r⁻¹ := by rw [transpose_mul, s1, ← e1, nonsing_inv_mul_cancel_left _ _ u]
  refine ⟨of fun i j => ⟨(p * r⁻¹) i j, r⁻¹ i j⟩, ⟨IsSymm.ext fun i j =>
    Complex.ext (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), pr.inv⟩, ?_⟩
  change fromBlocks (p * r⁻¹ * r⁻¹⁻¹) (-(r⁻¹ + p * r⁻¹ * r⁻¹⁻¹ * (p * r⁻¹))) r⁻¹⁻¹ (-(r⁻¹⁻¹ * (p * r⁻¹))) = _
  rw [nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, e1, transpose_neg, ← mul_assoc,
    eq_sub_of_add_eq a, sub_mul, neg_mul, one_mul, mul_nonsing_inv_cancel_right _ _ u]
  congr 1; abel

lemma mem_span_commutators (h : J₀ ∈ homogeneous_system_of_integral_extension L) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (e : ∀ x y, φ (ad L ℝ x *ᵥ y) = 0) (u : Fin n → ℝ) :
    φ u = 0 := by
  obtain ⟨v, wed_100⟩ : ∃ v, ∀ u, φ u = u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v := ⟨(scaled_mul_mem_filtration L ℝ)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun u => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (killing_det_ne_zero h).isUnit, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _⟩
  have : v = 0 := eq_zero_of_ad_eq_zero h (exists_endomorphism_of_transcendence_basis fun w y => congrArg _ (by
    rw [ad_mul_vec_eq_neg_swap, zero_mulVec, neg_eq_zero]
    refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℝ) h) (dotProduct_self_eq_zero.1 ?_)
    generalize hx : scaled_mul_mem_filtration L ℝ *ᵥ ad L ℝ y *ᵥ v = x
    conv_lhs => rw [dotProduct_comm]; congr; rfl; rw [← hx]
    have := e x y
    rw [wed_100, dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator, sub_mul, trace_sub, trace_mul_cycle (ad L ℝ y), trace_mul_cycle (ad L ℝ v)] at this
    rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc]
    exact this))
  rw [wed_100, this, mulVec_zero, dotProduct_zero]

theorem exists_theta_mem_mul_with_smul_identity (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) : local_automorphism_compatibility_criterion := by
  intro g n m L J₀ c h x hx
  haveI : PreconnectedSpace (prime_quotient_substitution_relations L J₀) := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨𝔰, s1, s2⟩ := (exists_affine_fourth_power_repr g).2.1
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (l1 g).1 _ c.mem
  rw [SiegelGeometry.finite_type_of_open_fiber_point] at deriv_eq_sub_base_value
  rw [(local_automorphism_compatibility c l1).2] at derivation_coordinate_eq_sum deriv_eq_sub_base_value
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := continuous_symplectic_family_aux (X := prime_quotient_substitution_relations L J₀) (Y := fun x => c.mul_vec_mem_ideal x.1)
    ((((real_linear_combination ℝ c).continuous_of_finiteDimensional.const_smul (2 : ℝ)).add continuous_const).comp continuous_subtype_val)
    (J_transpose _ _) (isUnit_iff_exists.2 ⟨-J (Fin g) ℝ, by rw [mul_neg, J_squared, neg_neg],
      by rw [neg_mul, J_squared, neg_neg]⟩)
    (fun x => (s2 _).1 (Submodule.span_mono (Set.image_mono fun A a => (s1 A).2 (bounded_adjoin_generator_1 c exists_affine_fourth_power_repr A a)) (mul_vec_mem_residue c x.1)))
    (derivation_residue_set c.transfer_derivation_bounds) (fun x => mul_vec_mem_residue c x.1) (fun x A a => by
      obtain ⟨y, w, rfl⟩ := (mem_real_span_of_rational_duals c A).1 a
      have eventually_one_le_weighted_norm_sq := (connectedComponentIn_subset _ _ x.2).1
      have b : ∀ (s : ℝ) y, exists_integral_commutator_expansion (c.mul_vec_mem_ideal x.1) (s • real_linear_combination ℝ c y) = (s * 2) • real_linear_combination ℝ c (ad L ℝ x.1 *ᵥ y) := fun s y => by
        rw [exists_integral_commutator_expansion, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, real_adjoint_commutator, smul_smul]
      rw [show exists_integral_commutator_expansion (c.mul_vec_mem_ideal x.1) (real_linear_combination ℝ c y + residue_subspace_element ℝ c w) = _ from adjoint_pairing_eq_twice c x.1 y w, b, b, mulVec_mulVec, mulVec_mulVec,
        ← pow_three' (ad L ℝ x.1), eventually_one_le_weighted_norm_sq, neg_mulVec, map_neg]
      module) (fun C hC x y => by
      have cm : ∀ u, C * real_linear_combination ℝ c u = real_linear_combination ℝ c u * C := fun u => hC _ ((mem_real_span_of_rational_duals c _).2 ⟨u, 0, by rw [map_zero, add_zero]⟩)
      have : ∀ u, (C * real_linear_combination ℝ c u).trace = 0 :=
        mem_span_commutators h (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ C ∘ₗ real_linear_combination ℝ c) fun x y => by
          change (C * real_linear_combination ℝ c _).trace = 0
          rw [linear_combination_commutator, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle C (real_linear_combination ℝ c y), cm x, sub_self]
      simp only [translation_cocycle_identity, mul_add, trace_add, Matrix.mul_smul, trace_smul, this])
    (x₁ := ⟨J₀, mem_connectedComponentIn h⟩) derivation_coordinate_eq_sum deriv_eq_sub_base_value ⟨x, hx⟩
  obtain ⟨τ, t1, t2⟩ := exists_cone_preimage shifted_commutator_sandwich_eq_zero mul_106
  exact ⟨τ, local_automorphism_compatibility_of_eq c l1 t1 t2⟩

end Sym_100.MatrixTopology_1
