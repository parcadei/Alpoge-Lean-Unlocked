import P.InvariantSiegelFamily_M72022
import P.ExistsMonicDivisionDegreeBound_M21288
set_option autoImplicit false

namespace ValuedFieldExtensions_3.Val
open IntermediateField ValuedFieldExtensions_6 Submodule Function Finset
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
theorem log_deriv_det_eq_scaled_det (D : Fin n → Derivation k L L) (u : Fin n → L) : eval_coordinate_pair D u = euler_derivation_extension D u :=
  (Matrix.det_transpose _).symm
theorem euler_derivation_eq_inv_prod [CharZero k] {y z : Fin n → L} (c : SeparatingLiftFamily k D y) (h : ∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) :
    euler_derivation_extension D z = (∏ j, z j)⁻¹ := by
  have e : ∀ a j, j ≤ a → D a (z j) = if a = j then 1 else 0 := fun a j l => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (derivation_mem_of_is_algebraic (D a) _ ⊤ (Set.subset_univ _) ⊥ (Set.forall_mem_image.2 fun m u => (c.dual a m).trans (if_neg (u.trans_le l).ne'))
      trivial (h j).2))).symm.trans (c.dual a j)
  rw [← log_deriv_det_eq_scaled_det, eval_coordinate_pair, Matrix.det_of_upperTriangular fun a j l => by rw [Matrix.of_apply, e a j l.le, if_neg (show a ≠ j from l.ne'), zero_div], ← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by rw [Matrix.of_apply, e j j le_rfl, if_pos rfl, one_div]

theorem exists_column_choice_for_det_product (valuation_small_coordinate_estimate : valuation_extension_condition_16) : signed_level_compact_cover_criterion := fun k L _ _ _ _ _ n D y cr E A r l l' l'' g s s' b hy hg hs hs' hb exists_preimage_of_mem_degree_zero s0 reg w => by
  simp only [log_deriv_det_eq_scaled_det]
  refine transcendence_basis_derivation_estimate cr.tb cr.dual hy hg hs hs' hb exists_preimage_of_mem_degree_zero s0 (fun a x m => ?_) (fun j O o ne => ?_) w
  · obtain ⟨x, e⟩ := mem_one.1 (derivation_mem_of_is_algebraic (D a) _ E (Set.range_subset_iff.2 hy) 1 (Set.forall_mem_range.2 fun i =>
      mem_one.2 ⟨if a = i then 1 else 0, by rw [cr.dual]; split_ifs <;> rfl⟩) m (cr.tb.isAlgebraic_field.1 x))
    exact e ▸ x.2
  obtain ⟨z, hz, lt⟩ := valuation_small_coordinate_estimate k L n D y cr _ A l s exists_preimage_of_mem_degree_zero (reg j) O o ne
  refine ⟨z, (euler_derivation_eq_inv_prod cr hz).trans_ne (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => (hz j).1)), ?_⟩
  rw [euler_derivation_eq_inv_prod cr hz, div_inv_eq_mul]
  exact lt

end
end ValuedFieldExtensions_3.Val
