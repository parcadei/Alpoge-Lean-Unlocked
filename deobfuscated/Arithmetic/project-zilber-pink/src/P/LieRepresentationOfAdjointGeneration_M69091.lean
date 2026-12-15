import P.TendstoOfFlatValuationTransfer_M84176
import P.ValueDirectSumGeLogCard_M29412
import P.CoeffMem_M79770

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R finite_scale_index.finitary_prime_condition
open Algebra (adjoin commute_of_mem_adjoin_self)
open indexed_polynomial_row (polynomial_base map_aeval_eq_zero_of_ker_le)
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ} {S T : polynomial_base n ℂ} {s t : complex_coordinate_condition n ℂ} (R : EquivariantProjection L T)

theorem matrix_ext_on_generators {κ : Type} {M N : Matrix κ (Fin n) ℂ} (a : ∀ t ∈ T, M *ᵥ t = N *ᵥ t) (b : ∀ i, M *ᵥ R.z i = N *ᵥ R.z i) : M = N := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, a _ (R.dec y).1, mulVec_sum, mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (projection_eq_smul_generator R i y).elim fun c k => by rw [k, mulVec_smul, mulVec_smul, b])
theorem weighted_projector_action (f : Fin R.m → ℂ) : (∀ t ∈ T, (∑ i, f i • R.π i) *ᵥ t = 0) ∧ ∀ j, (∑ i, f i • R.π i) *ᵥ R.z j = f j • R.z j := by
  exact ⟨fun t m => by simp [sum_mulVec, smul_mulVec, root_projection_eq_zero R _ m], fun j => by simp [sum_mulVec, smul_mulVec, projection_apply_basis]⟩
theorem killing_pairing_eq_sum_weights (p : s ∈ T) (q : t ∈ T) : killing_pairing_ne_zero L s t = ∑ i, R.α i s * R.α i t := by
  have k : ∀ i, (R.π i).trace = 1 := fun i => by
    choose φ h using fun j => projection_eq_smul_generator R i (Pi.single j 1)
    have e : ∀ a j, R.π i a j = φ j * R.z i a := fun a j => by simpa using congrFun (h j) a
    obtain ⟨a, z : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (basis_coordinate_ne_zero R i)
    refine mul_right_cancel₀ z (.trans ?_ ((congrFun (R.proj_comp_smul_add i).2.1 a).trans (one_mul _).symm))
    simp only [trace, diag_apply, mulVec, dotProduct, e, Finset.sum_mul, mul_right_comm]
  rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, matrix_ext_on_generators R (M := ad L ℂ s * ad L ℂ t) (N := ∑ i, (R.α i s * R.α i t) • R.π i) (fun y m => by
    rw [← mulVec_mulVec, (R.isolate_weight_component t q).1 y m, mulVec_zero, (weighted_projector_action R _).1 y m]) fun j => by
    rw [← mulVec_mulVec, ((R.isolate_weight_component t q).2 j).1, mulVec_smul, ((R.isolate_weight_component s p).2 j).1, smul_smul, mul_comm,
      (weighted_projector_action R fun i => R.α i s * R.α i t).2]]
  simp [trace_sum, k]
theorem nat_abs_le_level_bound : R.m ≤ n := by
  have : LinearIndependent ℂ R.z := Fintype.linearIndependent_iff.2 fun g h i => by
    simpa [mulVec_sum, mulVec_smul, projection_apply_basis, basis_coordinate_ne_zero R i] using congrArg (R.π i *ᵥ ·) h
  simpa using this.fintype_card_le_finrank
theorem complexity_select_option (p : s ∈ T) (ψ : ℂ → ℂ) (h : ψ 0 = 0) (k : ∀ μ, ψ μ * ψ μ = ψ μ) : ∑ i, ψ (R.α i s) • R.π i ∈ adjoin ℂ {ad L ℂ s} ∧
    (∑ i, ψ (R.α i s) • R.π i) * ∑ i, ψ (R.α i s) • R.π i = ∑ i, ψ (R.α i s) • R.π i := by
  obtain ⟨M, m, a⟩ := exists_bifiltration_of_centralizes (ad L ℂ s) ψ
  obtain ⟨b, c⟩ := weighted_projector_action R fun i => ψ (R.α i s)
  exact ⟨Set.mem_of_eq_of_mem (matrix_ext_on_generators R (fun t q => by rw [b t q, a 0 t (((R.isolate_weight_component s p).1 t q).trans (zero_smul ℂ t).symm), h, zero_smul])
    fun j => (c j).trans (a _ _ ((R.isolate_weight_component s p).2 j).1).symm) m, matrix_ext_on_generators R (fun t q => by rw [← mulVec_mulVec, b t q, mulVec_zero])
      fun j => by rw [← mulVec_mulVec, c, mulVec_smul, c, smul_smul, k]⟩

section
variable {v : Val ℂ} {ι κ μ : Type}
theorem sum_imaginary_smul_eq (k : ℤ) : v.ν k ≤ 1 := by
  exact intCast_mem (⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩,
    fun a b => (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩, fun a => (v.ν.map_neg _).trans_le a⟩ : Subring ℂ) k
theorem mem_span_bounded_kernel_vectors {A : Matrix ι κ ℂ} (a : SeparatingLevelCoordinates v 1 A) (k : ℤ) : SeparatingLevelCoordinates v 1 ((k : ℂ) • A) := by
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (sum_imaginary_smul_eq k) (v.ν.nonneg _) (a i j))
theorem period_embedding_of_projective_criterion [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : SeparatingLevelCoordinates v 1 A) (b : SeparatingLevelCoordinates v 1 B) : SeparatingLevelCoordinates v 1 (A * B) := by
  exact one_mul (1 : ℝ) ▸ a.mul b zero_le_one zero_le_one
theorem homogeneous_triple_comparison {d : ℕ} {i : Fin R.m} (h : valuative_subalgebra_condition v d (adjoin ℂ {ad L ℂ (R.c i)})) (l : Fin n) :
    v.ν (d * killing_pairing_ne_zero L (R.c i) (Pi.single l 1)) ≤ 1 := by
  classical
  have p := coeff_mem_1 R i
  have e : ad L ℂ (R.c i) = ∑ k ∈ (Finset.univ.image (R.A i)).erase 0, (k : ℂ) •
      ∑ j, (if R.α j (R.c i) = k then 1 else 0 : ℂ) • R.π j := matrix_ext_on_generators R (fun t q => by
    rw [sum_mulVec]
    simp only [(R.isolate_weight_component _ p).1 t q, smul_mulVec, (weighted_projector_action R _).1 t q, smul_zero, Finset.sum_const_zero])
    fun j => by
      rw [sum_mulVec]
      simp only [((R.isolate_weight_component _ p).2 j).1, smul_mulVec, (weighted_projector_action R _).2, root_apply_coroot_1, Int.cast_inj]
      by_cases z : R.A i j = 0 <;> simp [z]
  rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc]
  refine log_sum_le_weighted_fibre_sum _ zero_le_one fun a _ => period_embedding_of_projective_criterion (fun a b => ?_) (fun a b => ?_) a a
  · rw [e, Finset.smul_sum, Matrix.sum_apply]
    refine log_sum_le_weighted_fibre_sum _ zero_le_one fun k m => ?_
    obtain ⟨x, y⟩ := complexity_select_option R p (fun μ => if μ = k then 1 else 0) (if_neg (Int.cast_ne_zero.2 (Finset.ne_of_mem_erase m)).symm)
      fun μ => by split_ifs <;> simp
    rw [smul_comm]
    exact mem_span_bounded_kernel_vectors (h _ x y) k a b
  · rw [show ad L ℂ (Pi.single l 1) a b = (L.c l a b : ℤ) by simp [ad, Pi.single_apply]]
    exact sum_imaginary_smul_eq _

variable (σ : InvariantLieSubalgebra L S) (valuation_bound_polynomial_eval : IsScaledOrthogonalProjection L e S) (z : ∀ b, (∀ t ∈ S ⊓ T, ad L ℂ t *ᵥ b = 0) → b ∈ S ⊔ PeriodGrowthBounds L S)
include σ valuation_bound_polynomial_eval
theorem aeval_tower_eq_eval_map (m : s ∈ PeriodGrowthBounds L S) : e *ᵥ s = 0 := by
  exact σ.faithful_killing_representation fun y => (valuation_bound_polynomial_eval.2.1 s y).trans (σ.eve_101 s (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 m) _ (valuation_bound_polynomial_eval.le y))
theorem corrected_block_apply : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a := by
  exact fun a h => valuation_bound_polynomial_eval.adjoint_commutator_estimate σ (σ.sub a (valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.2 h))
include z R
theorem ad_commutes_projector : ∀ t ∈ T, ad L ℂ t * e = e * ad L ℂ t := by
  intro t m
  obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (z t fun u k => (R.isolate_weight_component u k.2).1 t m)
  exact valuation_bound_polynomial_eval.adjoint_commutator_estimate σ fun w k => by rw [ad_add_3, add_mulVec, ad_mul_vec_eq_zero_symm (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q w k), add_zero]; exact σ.sub y p w k
theorem lie_representation_of_adjoint_generation : ∃ s ∈ S ⊓ T, ∃ ρ ∈ adjoin ℂ {ad L ℂ s}, ρ * ρ = ρ ∧ (∀ t ∈ T, ρ *ᵥ t = 0) ∧ ∀ j, ρ *ᵥ R.z j = e *ᵥ R.z j := by
  classical
  have c : ∀ i, e *ᵥ R.z i = R.z i → R.c i ∈ S ⊓ T := fun i h => ⟨valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.2 (fixes_coefficient_of_fixes_vector R valuation_bound_polynomial_eval.1 (corrected_block_apply σ valuation_bound_polynomial_eval) (ad_commutes_projector R σ valuation_bound_polynomial_eval z) h), coeff_mem_1 R i⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S ⊓ T)
    (fun p : {i // e *ᵥ R.z i = R.z i} × Option {j // e *ᵥ R.z j = 0} => R.α p.1 - p.2.elim 0 fun j => R.α j) (by
      rintro ⟨⟨i, h⟩, _ | ⟨j, k⟩⟩
      · exact ⟨_, c i h, by simp [root_apply_coroot_2]⟩
      by_contra q
      replace q : ∀ t ∈ S ⊓ T, R.α i t = R.α j t := fun t m => by_contra fun u => q ⟨t, m, sub_ne_zero.2 u⟩
      have f := fixes_successor_vector R valuation_bound_polynomial_eval.1 (corrected_block_apply σ valuation_bound_polynomial_eval) (ad_commutes_projector R σ valuation_bound_polynomial_eval z) h
      obtain ⟨y, p, w, o, u⟩ := Submodule.mem_sup.1 (z (ad L ℂ (R.z (R.polynomial_family_relation_of_det_bound i)) *ᵥ R.z j) fun t m => by
        rw [exists_section_derivative_matrix, ((R.isolate_weight_component t m.2).2 _).1, ((R.isolate_weight_component t m.2).2 _).1, ((R.isolate_weight_component t m.2).2 _).2, q t m, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul,
          neg_smul, neg_add_cancel])
      have := congrArg (e *ᵥ ·) u
      simp only [mulVec_add, aeval_tower_eq_eval_map σ valuation_bound_polynomial_eval o, valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 p, ← commute_mul_vec (corrected_block_apply σ valuation_bound_polynomial_eval _ f), k, mulVec_zero, add_zero] at this
      rw [this, zero_add] at u
      refine lowering_operator_power_identity (adjoint_root_commutation_relations R i).1 (adjoint_root_commutation_relations R i).2.1 (basis_coordinate_ne_zero R j) 2 (by rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 j).1, ← q _ (c i h), root_apply_coroot_2])
        (eq_zero_of_central_trace_vanishes σ (u ▸ o) fun x r => by rw [killing_pairing_ne_zero, ad_skew_adjoint, mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 r _ (valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.2 f), mulVec_zero, dotProduct_zero, neg_zero]) fun l => ?_
      norm_cast
      positivity)
  obtain ⟨x, y⟩ := complexity_select_option R m.2 (fun μ => if ∃ i, e *ᵥ R.z i = R.z i ∧ R.α i s = μ then 1 else 0)
    (if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, none) ((sub_zero _).trans q)) fun μ => by split_ifs <;> simp
  refine ⟨s, m, _, x, y, (weighted_projector_action R _).1, fun j => ((weighted_projector_action R _).2 j).trans ?_⟩
  obtain k | k := idempotent_weight_vector_dichotomy R valuation_bound_polynomial_eval.1 (ad_commutes_projector R σ valuation_bound_polynomial_eval z) j
  · rw [if_pos ⟨j, k, rfl⟩, one_smul, k]
  · rw [if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, some ⟨j, k⟩) (sub_eq_zero.2 q), zero_smul, k]
theorem addition_formula_derivatives (m : s ∈ S ⊓ T) (h : ∀ i, e *ᵥ R.z i = R.z i → killing_pairing_ne_zero L (R.c i) s = 0) : s = 0 := by
  have k : ∀ i, ∀ t ∈ T, killing_pairing_ne_zero L (R.c i) t = R.α i t * killing_pairing_ne_zero L (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i) := fun i t p => by
    rw [killing_pairing_ne_zero, EquivariantProjection.c, ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ((R.isolate_weight_component t p).2 i).1, mulVec_neg, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have : ad L ℂ s * e = 0 := matrix_ext_on_generators R (fun t p => by
    rw [← mulVec_mulVec, (R.isolate_weight_component s m.2).1 _ (mul_vec_mem_of_commute_ad R (ad_commutes_projector R σ valuation_bound_polynomial_eval z) p), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain q | q := idempotent_weight_vector_dichotomy R valuation_bound_polynomial_eval.1 (ad_commutes_projector R σ valuation_bound_polynomial_eval z) i
      · rw [q, ((R.isolate_weight_component s m.2).2 i).1, (mul_eq_zero.1 ((k i s m.2).symm.trans (h i q))).resolve_right fun u => ?_, zero_smul]
        have := (killing_pairing_eq_sum_weights R (coeff_mem_1 R i) (coeff_mem_1 R i)).symm.trans (k i _ (coeff_mem_1 R i))
        simp only [u, mul_zero, root_apply_coroot_1] at this
        norm_cast at this
        simpa [cartan_diagonal_eq_two] using (Finset.sum_mul_self_eq_zero_iff _ _).1 this i (Finset.mem_univ i)
      · rw [q, mulVec_zero]
  exact σ.eq_zero_of_pairing_vanishes_1 m.1 (σ.eve_101 s fun a p => ad_mul_vec_eq_zero_symm (by rw [← valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 p, mulVec_mulVec, this, zero_mulVec]))
theorem torsion_points_over_number_field_bound {d : ℕ} (h : ∀ t ∈ S ⊓ T, valuative_subalgebra_condition v d (adjoin ℂ {ad L ℂ t})) :
    SeparatingLevelCoordinates v 1 ((((n.factorial * (n * (n * n) + 1) ^ n).factorial * (scaled_mul_mem_filtration L ℤ).det.natAbs * d ^ 2 : ℕ) : ℂ) • e) := by
  classical
  obtain ⟨s, m, ρ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := lie_representation_of_adjoint_generation R σ valuation_bound_polynomial_eval z
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ fun i : {i // e *ᵥ R.z i = R.z i} => R.c i
  have := Fintype.ofInjective a a1
  have cs : ∀ p, R.c (a p) ∈ S ⊓ T := fun p => ⟨valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.2 (fixes_coefficient_of_fixes_vector R valuation_bound_polynomial_eval.1 (corrected_block_apply σ valuation_bound_polynomial_eval) (ad_commutes_projector R σ valuation_bound_polynomial_eval z) (a p).2), coeff_mem_1 R _⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix κ κ ℤ, ∀ p q, G p q = ∑ j, R.A (a p) j * R.A (a q) j := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : Matrix κ (Fin n) ℂ, (∀ u, Hᵀ *ᵥ u = ∑ p, u p • R.c (a p)) ∧
      ∀ x p, ((H * scaled_mul_mem_filtration L ℂ) *ᵥ x) p = killing_pairing_ne_zero L (R.c (a p)) x := ⟨of fun p => R.c (a p), fun u => funext fun l => by
    simp [mulVec, dotProduct, mul_comm], fun x p => congrFun (mulVec_mulVec x _ _).symm p⟩
  have h3 : ∀ u, (H * scaled_mul_mem_filtration L ℂ) *ᵥ Hᵀ *ᵥ u = (Int.castRingHom ℂ).mapMatrix G *ᵥ u := fun u => funext fun p => by
    simp only [h2, h1, killing_pairing_ne_zero, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, killing_pairing_eq_sum_weights R (cs _).2 (cs _).2, root_apply_coroot_1]
    simp [mulVec, dotProduct, g, mul_comm]
  have h4 : ∀ u, Hᵀ *ᵥ u ∈ S ⊓ T := fun u => h1 u ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (cs p)
  have k : ∀ w ∈ S ⊓ T, (H * scaled_mul_mem_filtration L ℂ) *ᵥ w = 0 → w = 0 := fun w p q => addition_formula_derivatives R σ valuation_bound_polynomial_eval z p fun i o =>
    (Submodule.span_le (p := LinearMap.ker ((coordinate_bilinear_form L).flip w))).2 (Set.range_subset_iff.2 fun l => (h2 w l).symm.trans (congrFun q l))
      (a2.ge (Submodule.subset_span ⟨⟨i, o⟩, rfl⟩))
  have symmetric_shear_conjugation : G.det ≠ 0 := fun q => by
    obtain ⟨u, u0, u1⟩ := exists_mulVec_eq_zero_iff.2 (((Int.castRingHom ℂ).map_det G).symm.trans (by rw [q, map_zero]))
    exact u0 (funext (Fintype.linearIndependent_iff.1 a3 u ((h1 u).symm.trans (k _ (h4 u) ((h3 u).trans u1)))))
  have id : (G.det : ℂ) • e = (G.det : ℂ) • ρ + Hᵀ * ((Int.castRingHom ℂ).mapMatrix G.adjugate * (H * scaled_mul_mem_filtration L ℂ)) := matrix_ext_on_generators R (fun t p => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, add_le_mul_add_div t p, smul_zero, zero_add, ← mulVec_mulVec, ← sub_eq_zero]
    refine k _ (sub_mem (Submodule.smul_mem _ _ ⟨valuation_bound_polynomial_eval.le t, mul_vec_mem_of_commute_ad R (ad_commutes_projector R σ valuation_bound_polynomial_eval z) p⟩) (h4 _)) ?_
    rw [mulVec_sub, h3, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul, sub_eq_zero]
    exact congrArg _ (funext fun q => by rw [h2, h2, ← valuation_bound_polynomial_eval.2.1, valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (cs q).1])) fun j => by
      rw [add_mulVec, smul_mulVec, smul_mulVec, mul_pow_add_sq_le, ← mulVec_mulVec, ← mulVec_mulVec, show (H * scaled_mul_mem_filtration L ℂ) *ᵥ R.z j = 0 from
        funext fun q => (h2 _ q).trans (mul_left_cancel₀ two_ne_zero (by
          rw [← root_apply_coroot_2 R j, ← smul_eq_mul, killing_pairing_ne_zero, ← dotProduct_smul, ← mulVec_smul, ← ((R.isolate_weight_component _ (coeff_mem_1 R j)).2 j).1, ← neg_inj,
            ← ad_skew_adjoint, (R.isolate_weight_component _ (coeff_mem_1 R j)).1 _ (cs q).2]
          simp)), mulVec_zero, mulVec_zero, add_zero]
  have y : SeparatingLevelCoordinates v 1 ((d : ℂ) • (H * scaled_mul_mem_filtration L ℂ)) := fun p l => by
    simpa [← h2] using homogeneous_triple_comparison R (h _ (cs p)) l
  obtain ⟨q, hq⟩ : G.det * (scaled_mul_mem_filtration L ℤ).det ∣ ((n.factorial * (n * (n * n) + 1) ^ n).factorial * (scaled_mul_mem_filtration L ℤ).det.natAbs : ℕ) := by
    rw [Nat.cast_mul]
    refine mul_dvd_mul (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 symmetric_shear_conjugation) ?_)))
      (Int.dvd_natAbs.2 dvd_rfl)
    have c : Fintype.card κ ≤ n := a3.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ)
    have := det_le (A := G) (abv := AbsoluteValue.abs) (x := (n * (n * n) + 1 : ℕ)) fun p q => by
      rw [g]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (n * n : ℤ) fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul ((R.co _).2.2 j).2 ((R.co _).2.2 j).2 (abs_nonneg _) n.cast_nonneg))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (nat_abs_le_level_bound R)).trans (Nat.le_succ _)
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul (Nat.factorial_le c) (Nat.pow_le_pow_right (Nat.succ_pos _) c))
  have u : (Int.castRingHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℤ).adjugate * (H * scaled_mul_mem_filtration L ℂ)ᵀ = ((scaled_mul_mem_filtration L ℤ).det : ℂ) • Hᵀ := by
    rw [transpose_mul, show (scaled_mul_mem_filtration L ℂ)ᵀ = (Int.castRingHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℤ) from exists_endomorphism_of_transcendence_basis fun a b => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, scaled_pairing_comm]; rfl, ← Matrix.mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.one_mul]
  convert mem_span_bounded_kernel_vectors ((mem_span_bounded_kernel_vectors (h s m ρ r1 r2) (G.det * (scaled_mul_mem_filtration L ℤ).det * d)).add (period_embedding_of_projective_criterion (period_embedding_of_projective_criterion (A := (Int.castRingHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℤ).adjugate)
    (B := ((d : ℂ) • (H * scaled_mul_mem_filtration L ℂ))ᵀ) (fun _ _ => sum_imaginary_smul_eq _) fun i j => y j i) (period_embedding_of_projective_criterion (A := (Int.castRingHom ℂ).mapMatrix G.adjugate)
      (fun _ _ => sum_imaginary_smul_eq _) y))) q using 1
  rw [Nat.cast_mul, ← Int.cast_natCast, hq, transpose_smul, Matrix.mul_smul, u, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← sub_eq_iff_eq_add'.2 id]
  push_cast
  module
end

theorem proj_comp_smul_add (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : modular_matrix_condition_3 := by
  refine fun D => ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P inu_100 bifiltration_and_deriv_compatibility_of_over weierstrass_invariants_and_torsion_mem id p => ?_⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := valuation_of_lie_reduction lie_normalizer_reduction_1 D U y a inu_100 bifiltration_and_deriv_compatibility_of_over weierstrass_invariants_and_torsion_mem
  have σ := invariant_lie_subalgebra_of_derivation inu_100.1 ((lie_normalizer_reduction_1 D _ y).2 inu_100).2.1.ge
  obtain ⟨e, valuation_bound_polynomial_eval : IsScaledOrthogonalProjection D.L e _⟩ := proj (M := exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) fun w => σ.eq_zero_of_pairing_vanishes_1
  obtain ⟨T, t1, t2⟩ := exists_image_pair_of_cartier D.mem (ideal_tuple_of_separable_minpoly weierstrass_invariants_and_torsion_mem.2.1)
  obtain ⟨R⟩ := valuation_growth_condition_holds _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := torsion_points_over_number_field_bound R σ valuation_bound_polynomial_eval (fun b h => sup_le_sup inf_le_left orthogonal_iff_pairing_vanishes.le (determinant_product_equations_of_fintype b fun s m => h s ⟨m.1, t2 (mem_normalizer_iff_1.2 fun t q =>
    Set.mem_of_eq_of_mem (map_zeta_ratio_inv_action t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (weierstrass_invariants_and_torsion_mem.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, killing_pairing_ne_zero D.L (rational_to_complex_linear _ a) (rational_to_complex_linear _ b) = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [rational_to_complex_linear, scaled_mul_mem_filtration, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.eq_zero_of_pairing_vanishes_1 (sub_mem (Submodule.smul_mem _ (N : ℂ) (valuation_bound_polynomial_eval.le (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1))))) (ex_mem_closed_unit_ball p1))
      ((linear_map_mem_of_span (S := LinearMap.ker (coordinate_bilinear_form D.L _))).2 fun x m => show killing_pairing_ne_zero D.L _ _ = 0 by
        rw [← valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (ex_mem_closed_unit_ball p1), ← mulVec_smul, ← mulVec_sub, valuation_bound_polynomial_eval.2.1, valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (ex_mem_closed_unit_ball m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [rational_to_complex_linear, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))

theorem exists_idempotent_of_prime_components (B : transform_compatible n ℂ) (ψ : ℂ → ℂ) (h : ∀ μ, ψ μ = 0 ∨ ψ μ = 1) : ∃ π ∈ adjoin ℂ {B}, π * π = π ∧ MultiplicativeBifiltration B π ψ := by
  obtain ⟨M, m, a⟩ := exists_bifiltration_of_centralizes B ψ
  have c := (commute_of_mem_adjoin_self m).symm
  obtain ⟨k, hk⟩ := polynomial_lift_specialization (A := M - M ^ 2) fun μ t => by
    obtain ⟨w, wei_121, p, χ, q⟩ := exists_common_eigenvector (c.sub_left (c.pow_left 2)) t
    rw [sub_mulVec, pow_two, ← mulVec_mulVec, a χ w q, mulVec_smul, a χ w q] at p
    rcases h χ with r | r <;> simpa [r, wei_121] using p.symm
  refine ⟨_, mem_adjoin_singleton_trans m (Polynomial.aeval_mem_adjoin_singleton ℂ (p := 1 - (1 - .X ^ (k + 1)) ^ (k + 1)) M), ?_, fun μ w q =>
    (polynomial_intertwine_of_linear M _ _ w (a μ w q)).trans (by rcases h μ with r | r <;> simp [r])⟩
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact isIdempotentElem_one_sub_one_sub_pow_pow M _ (by rw [pow_succ, hk, zero_mul])
theorem determinant_equations_of_frame : continuous_measure_bound_1 := by
  classical
  intro n n' L L' T R e e' ψ δ 𝒜 _ ⟨⟨e1, _, e2, _⟩, _, p1, _, p2⟩ h hm π m i
  obtain ⟨f, hf⟩ := exists_bifiltration_of_mem_adjoin m
  have c := fun s k => (h s k).1
  choose χ hχ using fun j => eq_smul_of_root_vector R j (y := δ *ᵥ R.z j) fun s k => by
    conv_lhs => rw [← (h s k).2.1, ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion hm, ((R.isolate_weight_component s k).2 j).1, mulVec_smul]
  obtain ⟨b, evr_100, blm_100⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Fin R.m × Option (Fin R.m) // p.2 ≠ some p.1} => R.α p.1.1 - p.1.2.elim 0 R.α) (by
      rintro ⟨⟨j, _ | l⟩, k⟩
      · simpa using exists_nonzero_root_evaluation R j
      · simpa [sub_ne_zero] using exists_weight_ne R j l fun q => k (congrArg _ q.symm))
  have q : ψ * ad L ℂ b = ad L' ℂ (ψ *ᵥ b) * ψ := by
    conv_lhs => rw [← p1, Matrix.mul_assoc, ← c b evr_100, show ad L ℂ b * e = ad L ℂ (e *ᵥ b) * e from matrix_ext_on_generators R (fun t k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (R.isolate_weight_component b evr_100).1 _ (mul_vec_mem_of_commute_ad R c k), (R.isolate_weight_component _ (mul_vec_mem_of_commute_ad R c evr_100)).1 _ (mul_vec_mem_of_commute_ad R c k)]) fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        obtain k | k := idempotent_weight_vector_dichotomy R e1 c j
        · rw [k, ((R.isolate_weight_component b evr_100).2 j).1, ((R.isolate_weight_component _ (mul_vec_mem_of_commute_ad R c evr_100)).2 j).1, root_fixed_by_projection R e2 c k evr_100]
        · rw [k, mulVec_zero, mulVec_zero], ← Matrix.mul_assoc, p2, Matrix.mul_assoc, p1]
  obtain ⟨π', a1, a2, a3⟩ := exists_idempotent_of_prime_components (ad L' ℂ (ψ *ᵥ b)) (fun μ => if μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1 then 1 else 0)
    fun μ => by split_ifs <;> simp
  have k : ∀ (μ ν : ℂ) w, ad L ℂ b *ᵥ w = μ • w → δ *ᵥ w = ν • w → ((μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1) ↔ f ν = 1) →
      (ψ * π) *ᵥ w = (π' * ψ) *ᵥ w := fun μ ν w x y o => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a3 μ _ (by rw [mulVec_mulVec, ← q, ← mulVec_mulVec, x, mulVec_smul]), ← mulVec_smul]
    simp only [o]
    split_ifs with u
    · rw [hf ν w y, u]
    · refine congrArg _ (((smul_eq_zero.1 (?_ : (f ν - 1) • π *ᵥ w = 0)).resolve_left (sub_ne_zero.2 u)).trans (zero_smul _ _).symm)
      rw [sub_smul, one_smul, ← mulVec_smul, ← hf ν w y, mulVec_mulVec, i, sub_self]
  refine ⟨π', Algebra.adjoin_le (Set.singleton_subset_iff.2 (h b evr_100).2.2) a1, a2, matrix_ext_on_generators R (fun t o => k 0 1 t
    (((R.isolate_weight_component b evr_100).1 t o).trans (zero_smul ℂ t).symm) ((h t o).2.1.trans (one_smul ℂ t).symm) ⟨fun u => u.elim And.right
      fun ⟨j, x, _⟩ => (blm_100 ⟨(j, none), nofun⟩ ((sub_zero _).trans x)).elim, fun u => .inl ⟨rfl, u⟩⟩) fun j => k _ _ _
    ((R.isolate_weight_component b evr_100).2 j).1 (hχ j) ⟨fun u => u.elim (fun x => (blm_100 ⟨(j, none), nofun⟩ ((sub_zero _).trans x.1)).elim) fun ⟨l, x, y⟩ =>
      by_contra fun r => blm_100 ⟨(l, some j), fun t => r (Option.some.inj t ▸ y)⟩ (sub_eq_zero.2 x), fun u => .inr ⟨j, rfl, u⟩⟩⟩

end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
