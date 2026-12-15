module
public import P.ExistsMarkedCurveFamily_M05217
public import P.SolutionSizeBoundOfIndependentCols_M81372
public import P.WeightedLatticeBasis_M44847

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField AbcStatement_1

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem coeff_eq_of_sum_smul_eq {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem approximation_bound_of_product_expansion (hG : Num_100 G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (h_loc_17865 : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : finite_family_approximation_condition F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (field_weight_filtration F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.univ_card_le_iterate (hG.card_fun_le_iterate_succ (hG.card_fin_le_iterate hm) hα)) (by omega)
    refine (field_weight_filtration F J).bound_of_disjoint_prime_supports hG hcard fun τ _ => (field_weight_filtration F J).mat_101 hG (hG.up (hc τ) (by omega)) ?_
    have pol_110 : (field_weight_filtration F J).size (T τ j) ≤ 1 :=
      field_size_le_iff.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact pol_110.trans hG.one_le_log_norm_discr_sum
  · simp only [h_loc_17865, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem integral_structure_matrices.approximation_mul (hG : Num_100 G) (he : integral_structure_matrices F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, finite_family_approximation_condition F J e m (G^[i] b) (u a)) (hw : finite_family_approximation_condition F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (field_weight_filtration F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T h_le_3913 h_loc_17865 using hT
  choose y hy h_loc_19086 using fun a => approximation_bound_of_product_expansion hG hα hm h_le_3913 h_loc_17865 (hu a)
  obtain ⟨z, hz, hzeq⟩ := approximation_bound_of_product_expansion hG hα hm h_le_3913 h_loc_17865 hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have h_loc_504 : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [h_loc_19086, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have h_exists_165 : ∃ c, A.mulVec c = z := ⟨d, coeff_eq_of_sum_smul_eq hβ (by rw [← h_loc_504 d, hd, hzeq])⟩
  obtain ⟨c, hc, h_loc_24499⟩ := exists_bounded_mul_vec_solution hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz h_exists_165
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [h_loc_504, h_loc_24499, ← hzeq]

end w_arith.scalar_extension_condition_1
