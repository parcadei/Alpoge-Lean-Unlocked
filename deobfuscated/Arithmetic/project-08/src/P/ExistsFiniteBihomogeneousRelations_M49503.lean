module
public import P.EffectiveFormBoundMono_M13607

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem specialize_mv_polynomial {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, val_int_cast z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [residue_congr_mul z hp.1 (hu i), hp.2]; rfl⟩

private theorem specialises_valuation {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : Specialises_1 u (z.val ∘ u) :=
  fun f hf => by rw [← (specialize_mv_polynomial z u hu f).2, hf, place_val_zero]

private theorem specialises_quotient (hz : ChartedDeformationData z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : Bounded_1 e a) (hb : Bounded_1 e b) (analytic_polynomial_condition_of_special_linear : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (wed_100 : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ Quo_100 e (z.val ∘ u) (z.val x) := by
  obtain ⟨h_loc_5200, hbv⟩ := specialize_mv_polynomial z u hu b
  obtain ⟨h_le_6884, hav⟩ := specialize_mv_polynomial z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq analytic_polynomial_condition_of_special_linear (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := val_aeval_div z hz h_le_6884 h_loc_5200 wed_100
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact wed_100, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem bounded_of_variable_or_constant {σ : Type} (k : ℕ) : Bounded_1 k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace AnalyticLocalSection
variable (X : AnalyticLocalSection)

private def exists_finite_bihomogeneous_relations : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem relation_mem_of_generators : ∀ l, X.exists_finite_bihomogeneous_relations l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem alg_of_size_relations {g : ℕ} (hS : X.Pol_100 g) : ∀ l, Alg_102 g X.y (X.exists_finite_bihomogeneous_relations l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem restrict_extended_coordinates : X.exists_finite_bihomogeneous_relations ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem extended_coordinates_generate {g : ℕ} (hS : X.Pol_100 g) : gen X.exists_finite_bihomogeneous_relations = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem card_variables_le_size_1 {g : ℕ} (hS : X.Pol_100 g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem card_variables_le_size {g : ℕ} (hS : X.Pol_100 g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem quot_of_size_of_mem_gen (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g : ℕ} (hS : X.Pol_100 g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, Alg_102 g X.y (u l)) {x : X.K} (hx : Alg_102 g X.y x)
    (hxu : x ∈ gen u) : Quo_100 (G g) u x :=
  exists_bihomogeneous_coordinates.2.2.2.2.1 (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.indexed_field_of_size_bounds X hS) g ι u x ⟨card_variables_le_size_1 hS, hc, hu⟩ hx hxu

private theorem bounded_relation_specialization (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g e : ℕ} (hS : X.Pol_100 g)
    (hE : ¬ Exceptional_1 e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : Bounded_1 (G g) b) (analytic_polynomial_condition_of_special_linear : aeval X.exists_finite_bihomogeneous_relations b ≠ 0) : X.z.val (aeval X.exists_finite_bihomogeneous_relations b) ≠ 0 := by
  intro wed_100
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.indexed_field_of_size_bounds X hS) (G g)
    _ X.exists_finite_bihomogeneous_relations _ b restrict_extended_coordinates (fun l => alg_111 (alg_of_size_relations hS l) (hG.weight_lt_of_boundary_bound g).le) hb analytic_polynomial_condition_of_special_linear
  have h0 := hH ℚ (X.z.val ∘ X.exists_finite_bihomogeneous_relations) (specialises_valuation X.z X.exists_finite_bihomogeneous_relations relation_mem_of_generators)
    (by rw [← (specialize_mv_polynomial X.z X.exists_finite_bihomogeneous_relations relation_mem_of_generators b).2]; exact wed_100)
  refine hE ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 he, ?_⟩
  have hc : (X.z.val ∘ X.exists_finite_bihomogeneous_relations) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) restrict_extended_coordinates
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem val_ne_zero_of_bounded_size (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g e k : ℕ} (hS : X.Pol_100 g) (hR : point_complexity_bound e X.y X.z)
    {x : X.K} (hx : Alg_102 k X.y x) (hk : k ≤ e) (h_loc_16545 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (exists_bihomogeneous_coordinates.1 (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.indexed_field_of_size_bounds X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (alg_111 hx hk)
  have h2 := hR x⁻¹ (alg_111 hi h_loc_16545)
  intro h0
  have h := residue_congr_mul X.z h1 h2
  rw [mul_inv_cancel₀ hx0, val_100, h0, zero_mul] at h
  exact one_ne_zero h

private theorem bounded_polynomial_evaluation_at_point (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g e : ℕ} (hS : X.Pol_100 g)
    (hR : point_complexity_bound e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, Alg_102 g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : Bounded_1 (G g) b) (analytic_polynomial_condition_of_special_linear : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : Alg_102 (G (G g)) X.y (aeval u b) :=
    (exists_bihomogeneous_coordinates.2.1 (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.indexed_field_of_size_bounds X hS) (G g) ι).1 u _
      (fun l => alg_111 (hu l) (hG.weight_lt_of_boundary_bound g).le) ⟨b, 1, hb, bounded_of_variable_or_constant _, by simp, by rw [map_one]; exact one_mul _⟩
  exact val_ne_zero_of_bounded_size exists_bihomogeneous_coordinates hS hR hs ((hG.weight_lt_of_boundary_bound _).le.trans he) he analytic_polynomial_condition_of_special_linear

private theorem arithmetic_scale_of_wronskian_bounds {G' : ℕ → ℕ} (hL : Lift G G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g : ℕ} {J : ℝ}
    (h : X.Wro_100 G' g J) : X.ArithmeticScaleConditions g g J := by
  obtain ⟨hS, hT, g', hg', h_loc_11949, h_loc_9104⟩ := h
  have hG := hL.1
  have h_loc_24954 : g ≤ G' g' := hg'.trans ((hG.le_iterate_of_growth 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 h_loc_24954).trans h_loc_11949.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_loc_24954) (ht_nonneg_of_number_field _)).trans (h_loc_11949.2 k)
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ :=
    quot_of_size_of_mem_gen exists_bihomogeneous_coordinates hS X.exists_finite_bihomogeneous_relations (card_variables_le_size hS) (alg_of_size_relations hS) hf ((extended_coordinates_generate hS).symm ▸ IntermediateField.mem_top)
  have wed_100 := bounded_relation_specialization hG exists_bihomogeneous_coordinates hS (fun h => h_loc_9104 (Or.inl h))
    ((hG.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb analytic_polynomial_condition_of_special_linear
  exact (specialises_quotient X.z X.isLocal relation_mem_of_generators ha hb analytic_polynomial_condition_of_special_linear hx wed_100).1

private theorem specialization_nonzero_and_height {G' : ℕ → ℕ} (hL : Lift G G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (hQ : quot_of_size_height_bound G) {g : ℕ}
    {J : ℝ} (h : X.ArithmeticScaleConditions g (G' g) J) (f : X.K) (hf : Alg_102 g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, h_loc_11949, hR⟩ := h
  have hG := hL.1
  have exists_strip_exp_power : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.iterate_le_size_add_mul hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := exists_strip_exp_power 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := exists_strip_exp_power 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.add_le_iterate_succ_of_le_iterate_2 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans h_loc_11949.1
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => val_ne_zero_of_bounded_size exists_bihomogeneous_coordinates hS hR hf (exists_strip_exp_power 0 (by norm_num)) (exists_strip_exp_power 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := h_loc_11949.2 k
      have := ht_nonneg_of_number_field (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ :=
      quot_of_size_of_mem_gen exists_bihomogeneous_coordinates hS X.exists_finite_bihomogeneous_relations (card_variables_le_size hS) (alg_of_size_relations hS) hf ((extended_coordinates_generate hS).symm ▸ IntermediateField.mem_top)
    have wed_100 := bounded_polynomial_evaluation_at_point hG exists_bihomogeneous_coordinates hS hR h3 (alg_of_size_relations hS) hb analytic_polynomial_condition_of_special_linear
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.exists_finite_bihomogeneous_relations) (X.z.val f) (specialises_quotient X.z X.isLocal relation_mem_of_generators ha hb analytic_polynomial_condition_of_special_linear hx wed_100).2
    have hl : ∀ l, ht ((X.z.val ∘ X.exists_finite_bihomogeneous_relations) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.exists_finite_bihomogeneous_relations) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_variables_le_size hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl))
      exact (hG.mat_101 (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (exists_strip_exp_power 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.exists_finite_bihomogeneous_relations) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 h_loc_16021]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_loc_16021
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := quot_of_size_of_mem_gen exists_bihomogeneous_coordinates hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have wed_100 := bounded_polynomial_evaluation_at_point hG exists_bihomogeneous_coordinates hS hR h3 hS.size.1 hb analytic_polynomial_condition_of_special_linear
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (specialises_quotient X.z X.isLocal X.mem.1 ha hb analytic_polynomial_condition_of_special_linear hx wed_100).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg_of_number_field _)))

end AnalyticLocalSection

theorem extended_weight_bound : admissibility_core_hypothesis_1 := fun _ _ hL exists_bihomogeneous_coordinates hQ _ _ _ =>
  ⟨AnalyticLocalSection.arithmetic_scale_of_wronskian_bounds hL exists_bihomogeneous_coordinates, AnalyticLocalSection.specialization_nonzero_and_height hL exists_bihomogeneous_coordinates hQ⟩

end w_arith.V.EffectiveHeightBounds
