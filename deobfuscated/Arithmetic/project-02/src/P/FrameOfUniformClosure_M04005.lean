import P.AffineRatioCoverBounds_M31453
import P.TraceDualBasisMul_M69798

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuedExtension_2

theorem frame_of_uniform_closure (h : UniformClosureHypotheses) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (exists_bounded_irreducible_cover W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_adjoin_transcendental hf
  obtain ⟨Λ⟩ := exists_residue_basis_lifts_1 h hW hf
  have hcard := card_coordinate_extension h hW hf Λ
  let h_ne_zero_720 := Basis.mk (alg_100 h hW hf Λ) (valuation_extension_estimate h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := h_ne_zero_720.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, h_ne_zero_720]
  have h_le_3501 : ∀ a, β a ∈ preserves_product_and_polynomial_of_approx W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∀ a, ∀ V ∈ exists_bounded_irreducible_cover W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (h_ne_zero_720.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← h_ne_zero_720.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact exists_embedding_tensor_retraction h hW hf Λ (a := fun i => (h_ne_zero_720.repr x i : L)) (fun i => (h_ne_zero_720.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, valuation_lt_one_on_cover h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (h_le_3501 a) (h_le_3501 a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have dif_105 : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨vanish_of_mul_vec_eq_zero, hV0⟩ := cl.2.1
  have u := valuation_bound_of_integral_coordinates_1 h hW hf β h_le_3501 co_mul_vec_eq_map_of_real_mul_vec vanish_of_mul_vec_eq_zero hV0
  rw [← dif_105] at u
  have hW' := (pow_mul_aeval_mem_graded h hW hV0 _).1 ((vanish_of_mul_vec_eq_zero.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((valuation_eval_lt_one_iff h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, h_le_3501, fun a a' => hp a a', ⟨c0, (valuation_eq_one_iff_unit W c0).1 v1⟩, co_mul_vec_eq_map_of_real_mul_vec⟩

end w_arith.UniformTestBounds
