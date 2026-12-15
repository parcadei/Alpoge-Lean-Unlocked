import P.MatrixSubstitution_M39432

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial

namespace exceptional_grid_density

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def auxiliary_graph_polynomial (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem eval_auxiliary_graph_polynomial (w x : ι → L) : eval x (auxiliary_graph_polynomial w) = ∑ a, w a * x a := by
  simp [auxiliary_graph_polynomial]

theorem auxiliary_graph_polynomial_ne_zero {w : ι → L} (hw : w ≠ 0) : auxiliary_graph_polynomial w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [eval_auxiliary_graph_polynomial, Pi.single_apply] using this

theorem auxiliary_graph_degree_le_one (w : ι → L) (i : ι) : (auxiliary_graph_polynomial w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end exceptional_grid_density

open exceptional_grid_density in
theorem mv_polynomial_identity_1 : exceptional_grid_density := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, auxiliary_graph_polynomial w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    auxiliary_graph_polynomial_ne_zero fun h => h0 (h ▸ hw)
  have exists_weighted_homogeneous_monic_relation : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => auxiliary_graph_degree_le_one w i).trans (by simpa using hc)
  by_contra eva_108
  push Not at eva_108
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) exists_weighted_homogeneous_monic_relation fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, house_zero_2⟩ := eva_108 u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [eval_auxiliary_graph_polynomial]
  rw [← house_zero_2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end w_arith.witt_homogeneous_certificate.operator_compatibility
