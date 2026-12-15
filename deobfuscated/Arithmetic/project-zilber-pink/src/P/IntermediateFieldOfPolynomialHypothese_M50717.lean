import P.PadicComplexValuation_M83859
import P.PairingRadicalEqZero_M95035
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
variable {n m k : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m}

def local_parameter (x : complex_coordinate_condition n ℤ) : complex_coordinate_condition n ℂ := fun i => x i
def intermediate_field_of_polynomial_hypotheses (x : complex_coordinate_condition n ℚ) : complex_coordinate_condition n ℂ := fun i => x i
def not_mem_of_residue_relations (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : InvariantTensorStabilizer) (M : Matrix (Fin m) (Fin n) ℤ)
theorem local_parameter_ad_mul_vec (x y : complex_coordinate_condition n ℤ) : local_parameter (ad L ℤ x *ᵥ y) = B L (local_parameter x) (local_parameter y) := funext fun i => by
  simp only [local_parameter, bracket_eq_ad_mul_vec_1, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem bilinear_form_transform (x y : complex_coordinate_condition n ℚ) : intermediate_field_of_polynomial_hypotheses (ad L ℚ x *ᵥ y) = B L (intermediate_field_of_polynomial_hypotheses x) (intermediate_field_of_polynomial_hypotheses y) := funext fun i => by
  simp [intermediate_field_of_polynomial_hypotheses, bracket_eq_ad_mul_vec_1, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem local_parameter_mul (x : complex_coordinate_condition n ℤ) : local_parameter (M *ᵥ x) = not_mem_of_residue_relations M *ᵥ local_parameter x := funext fun i => by simp [local_parameter, not_mem_of_residue_relations, mulVec, dotProduct]
theorem matrix_lift_mul_2 (x : complex_coordinate_condition n ℚ) : intermediate_field_of_polynomial_hypotheses (M.map Int.cast *ᵥ x) = not_mem_of_residue_relations M *ᵥ intermediate_field_of_polynomial_hypotheses x := funext fun i => by simp [intermediate_field_of_polynomial_hypotheses, not_mem_of_residue_relations, mulVec, dotProduct]
theorem block_coordinates_mul_vec (x : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (graph_coordinates M *ᵥ x) = not_mem_of_residue_relations M *ᵥ block_mem_lie_algebra_iff x := funext fun i => by simp [block_mem_lie_algebra_iff, graph_coordinates, not_mem_of_residue_relations, mulVec, dotProduct]
theorem local_parameter_fixed (x : complex_coordinate_condition n ℤ) : S σ (local_parameter x) = local_parameter x := funext fun _ => map_intCast σ _
theorem matrix_action_invariant (x : complex_coordinate_condition n ℚ) : S σ (intermediate_field_of_polynomial_hypotheses x) = intermediate_field_of_polynomial_hypotheses x := funext fun _ => map_ratCast σ _
theorem scalar_action_mul_vec (x : complex_coordinate_condition n ℂ) : S σ (not_mem_of_residue_relations M *ᵥ x) = not_mem_of_residue_relations M *ᵥ S σ x :=
  (apply_mul_vec σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem local_parameter_one_1 (i : Fin n) : local_parameter (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [local_parameter, Pi.single_apply]
theorem transform_single_one (i : Fin n) : intermediate_field_of_polynomial_hypotheses (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [intermediate_field_of_polynomial_hypotheses, Pi.single_apply, h]
theorem rat_matrix_map_injective : Function.Injective (intermediate_field_of_polynomial_hypotheses (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem GeneratedFunctionAlgebra.not_mem_of_residue_relations {E : IntermediateField ℚ ℂ} {x : complex_coordinate_condition n ℂ} (h : GeneratedFunctionAlgebra E x) : GeneratedFunctionAlgebra E (not_mem_of_residue_relations M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem mul_vec_mem_of_columns_mem {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (complex_coordinate_condition m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : complex_coordinate_condition n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem exists_kernel_vector_or_bounded_multiplier {Λ : Submodule ℤ (complex_coordinate_condition m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : IntegralLieBracket n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ local_parameter x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ local_parameter x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ local_parameter x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, local_parameter, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ local_parameter x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ local_parameter x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → transform_compatible n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * not_mem_of_residue_relations (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have cont_diff_at_smul_fderiv_apply : ∀ x : complex_coordinate_condition n ℂ, Θ * ∑ i, x i • not_mem_of_residue_relations (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_sum_1, ad_smul_of_comm_ring, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : transform_compatible n ℤ, Θ * not_mem_of_residue_relations M = Θ * not_mem_of_residue_relations N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ local_parameter (w i j) = Θ *ᵥ local_parameter (-w j i) by
      rw [show local_parameter (-w j i) = -local_parameter (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, prod_linear_combinations_eq_det_smul])) k
  · rw [show not_mem_of_residue_relations (∑ k, c i k j • c k) = ∑ k, local_parameter (w i j) k • not_mem_of_residue_relations (c k) from Matrix.ext fun p q => by
      simp only [not_mem_of_residue_relations, local_parameter, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show not_mem_of_residue_relations (c i * c j - c j * c i) = not_mem_of_residue_relations (c i) * not_mem_of_residue_relations (c j) - not_mem_of_residue_relations (c j) * not_mem_of_residue_relations (c i) from
      Matrix.ext fun p q => by simp [not_mem_of_residue_relations, mul_apply], cont_diff_at_smul_fderiv_apply, hw, bracket_eq_ad_mul_vec_1, ad_mul_vec_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec y, mulVec_mulVec y, ← cont_diff_at_smul_fderiv_apply]; rfl
theorem exists_invertible_matrix_of_embeddings {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : complex_coordinate_condition k ℂ →ₗ[ℂ] complex_coordinate_condition m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ local_parameter x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ not_mem_of_residue_relations M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (not_mem_of_residue_relations _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem fixed_of_rational_approximation (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {c : ℂ} (h : ∀ σ : InvariantTensorStabilizer, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, exists_square_decomposition_of_quartic⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (exists_square_decomposition_of_quartic 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : complex_coordinate_condition n ℚ) : ∃ (d : ℤ) (x : complex_coordinate_condition n ℤ), d ≠ 0 ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x = (d : ℚ) • q ∧ local_parameter x = (d : ℂ) • intermediate_field_of_polynomial_hypotheses q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem bounded_generated_family_transfer (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ local_parameter x) (v : complex_coordinate_condition n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, map_smul_semilinear, mulVec_sub, mulVec_smul, reindex_reindex_1, h, smul_zero, sub_zero]
  choose q hq using fun i => fixed_of_rational_approximation a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show intermediate_field_of_polynomial_hypotheses q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ local_parameter x = Θ *ᵥ local_parameter 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show local_parameter 0 = (0 : complex_coordinate_condition n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [local_parameter, d, e0] using (congrFun hx k).symm

theorem height_bound_of_valuation_bounds {Q A B : transform_compatible n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_quadratic_lie_separator h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : complex_coordinate_condition n ℝ} {J' : complex_coordinate_condition m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ homogeneous_system_of_integral_extension L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (exists_common_valuation_denominator : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ homogeneous_system_of_integral_extension L := by
  have e' : ∀ s (M : transform_compatible n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have exists_unique_adic_variable_lift : ∀ s, R s * affine_map_intertwines L J = affine_map_intertwines L' J' * R s := fun s => by
    rw [affine_map_intertwines, affine_map_intertwines, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (fiber_matrix_pos_def h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * finite_scale_index.L.finite_type_of_open_fiber_point L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (fiber_matrix_pos_def h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, scaled_mul_mem_filtration_transpose, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, neg_pos]
    refine height_bound_of_valuation_bounds q ?_ (mt (exists_common_valuation_denominator x) x0)
    change _ = -(_ * ad L ℝ (affine_map_intertwines L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := parabolic_lie_automorphism_affine h.1 (affine_map_intertwines L' J' *ᵥ R s *ᵥ x)
    rw [hom_200 h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * finite_scale_index.L.finite_type_of_open_fiber_point L' J' = -(finite_scale_index.L.finite_type_of_open_fiber_point L' J' * ad L' ℝ (affine_map_intertwines L' J' *ᵥ R s *ᵥ x)) := by
      rw [finite_scale_index.L.finite_type_of_open_fiber_point, mul_neg, neg_mul, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, exists_unique_adic_variable_lift, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem intertwine_lie_action {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ homogeneous_system_of_integral_extension L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (block_mem_lie_algebra_iff J) y = B L' (block_mem_lie_algebra_iff J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (exists_common_valuation_denominator : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ homogeneous_system_of_integral_extension L := by
  have e : ∀ s x, block_mem_lie_algebra_iff ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ block_mem_lie_algebra_iff x := fun s x =>
    (complexify_mul_vec_1 _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => block_map_injective (by simp only [← mulVec_mulVec, e, coordinates_ad_mul_vec, hm]))
    (fun s => ext_iff_mulVec.2 fun v => block_map_injective (by simp only [← mulVec_mulVec, e, coordinates_ad_mul_vec, hj]))
    (fun x a => block_map_injective (inj _ fun s b => (e s x).symm.trans (congrArg block_mem_lie_algebra_iff (a s b)))) fun x a => block_map_injective (exists_common_valuation_denominator _ fun y => by
      rw [bracket_eq_ad_mul_vec_1, ad_complexification, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : J ∈ homogeneous_system_of_integral_extension L) (a : ∀ w ∈ W, S exists_alg_equiv_of_fixed_values w ∈ W) (b : ∀ w ∈ W, B L (block_mem_lie_algebra_iff J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem faithful_killing_representation : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((constant_coeff_pos_of_quadratic h.2).dotProduct_mulVec_pos (stabilizer_map_ne_zero (σ := exists_alg_equiv_of_fixed_values) d)).ne'
  have e : (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(scaled_mul_mem_filtration L ℂ * (1 + (2 : ℂ) • ad L ℂ (block_mem_lie_algebra_iff J) ^ 2)) := by
    rw [complex_filtration_equals_real_image, ad_complexification, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S exists_alg_equiv_of_fixed_values w) = w from subspace_image_involution w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem exists_approx_of_decomposition_invariant (s : Lie.Sub L W) {z : complex_coordinate_condition n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_orthogonal_projection_1 W (faithful_killing_representation h a b) z
  refine ⟨u, u1, fun w d => faithful_killing_representation h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [prod_linear_combinations_eq_det_smul, neg_dotProduct, bracket_eq_ad_mul_vec_1, ad_skew_adjoint, neg_neg]
  exact mem_subfield_of_algebraic_sequence _ (s w d x e)

end finite_scale_index.LT.A
