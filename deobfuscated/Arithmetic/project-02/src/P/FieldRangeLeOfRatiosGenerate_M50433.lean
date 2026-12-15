module

public import P.ExistsMultipleOfEigenvalueMem_M66744
public import P.FinsetSumCharacterCongr_M90102

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
def field_range_le_of_ratios_generate (G : ReductionCompatible W j) (c : Prop) [Decidable c] : ReductionCompatible W (j + 1) := fun L => if c then reduction_compatible_succ G L else G.up (j + 1) L
theorem character_sum_eq_range (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) (d : ℕ) :
    reduction_finset_element G g s d = prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => field_range_le_of_ratios_generate G (l ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := rfl
theorem conditional_eq_of_true (G : ReductionCompatible W j) {c : Prop} [Decidable c] (hc : c) : field_range_le_of_ratios_generate G c = reduction_compatible_succ G := funext fun _ => ite_eq_left hc
theorem conditional_lift_of_not (G : ReductionCompatible W j) {c : Prop} [Decidable c] (hc : ¬c) : field_range_le_of_ratios_generate G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem siegel_uniformization_of_fibre (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := uniformization_of_reduction_ne_zero (reduce_fiber_coordinate_ne_zero g l)
theorem linear_independent_reduced_pair (g : fib_100 p j) (s : Finset ℕ) : joint_observable_condition fun i : s => even_coordinate_form (exists_fraction_of_adjoin_eq g i) :=
  (joint_iff_marginals_and_independence.1 (uniformization_even_coordinates g (Function.Embedding.subtype (· ∈ s)))).2
theorem joint_observable_of_uniformization_1 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : joint_observable_condition fun i : (Finset.univ : Finset σ) => E i :=
  (joint_iff_marginals_and_independence.1 (hE.comp (uniform_fibers_of_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem uniformization_pair_of_ne {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : siegel_uniformization_1 (exi_114 (E a) (E b)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem siegel_uniformization_update {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    siegel_uniformization_1 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem transpose_mul_block_diagonal {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    gram_form_eq_quadratic_of_sum q ι (∑ β, c β • a β) = polynomial_expression_bound_map_of_monomials c fun β => gram_form_eq_quadratic_of_sum q ι (a β) := by
  classical
  funext ω
  rw [polynomial_expression_bound_map_of_monomials]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [gram_form_eq_quadratic_of_sum]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, form_add_period, gram_form_smul, ← ih]
theorem matrix_action_fraction_generators {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → characteristic_locus → R)
    (a : σ) (r : σ → R) :
    (fun α => polynomial_expression_bound_map_of_monomials (M.updateRow a r α) E) = Function.update (fun α => polynomial_expression_bound_map_of_monomials (M α) E) a (polynomial_expression_bound_map_of_monomials r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : characteristic_locus → ZMod (p ^ (j + 1))}
include h hG
theorem equivariant_field_range : EquivariantFiltrationAssignment (field_range_le_of_ratios_generate G c) := by
  by_cases hc : c
  exacts [conditional_eq_of_true G hc ▸ hG.filtration_assignment_equivariant h, conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h j.le_succ).1]
theorem ratio_range_smul (β : (ZMod (p ^ (j + 1)))ˣ) (hL : siegel_uniformization_1 L) : field_range_le_of_ratios_generate G c (fun ω => β * L ω) = field_range_le_of_ratios_generate G c L := by
  by_cases hc : c
  exacts [conditional_eq_of_true G hc ▸ hG.valuation_eval_eq_one h β hL, conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h j.le_succ).2.2.2.1 β L hL]
theorem dyadic_tail_sum_le_sq (hc : c → c') : Le (field_range_le_of_ratios_generate G c) (field_range_le_of_ratios_generate G c') := by
  by_cases h₁ : c
  · rw [conditional_eq_of_true G h₁, conditional_eq_of_true G (hc h₁)]
    exact hG.le_refl_2 h
  by_cases h₂ : c'
  · rw [conditional_lift_of_not G h₁, conditional_eq_of_true G h₂]
    exact hG.up_le_1
  · rw [conditional_lift_of_not G h₁, conditional_lift_of_not G h₂]
    exact (hG.lifted_filtration_properties h j.le_succ).2.1
theorem field_range_le_valuation_condition : Le (field_range_le_of_ratios_generate G c) (witt_lift_matrix_condition W) := by
  by_cases hc : c
  exacts [conditional_eq_of_true G hc ▸ hG.measure_le_matrix_condition h, conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h j.le_succ).2.2.1]
theorem field_range_direct_sum (hL : siegel_uniformization_1 (exi_114 L L')) :
    field_range_le_of_ratios_generate G c (fun ω => L ω + p * L' ω) ⊞₂ field_range_le_of_ratios_generate G c' L' = field_range_le_of_ratios_generate G c L ⊞₂ field_range_le_of_ratios_generate G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (dyadic_tail_sum_le_sq h hG hc).local_data_add_nsmul (equivariant_field_range h hG).eqv (equivariant_field_range h hG).eqv p hL
  · rw [conditional_eq_of_true G (Classical.not_imp.1 hc).1, conditional_lift_of_not G (Classical.not_imp.1 hc).2]
    exact hG.add_prime_mul_boxplus_up h hL
theorem combined_coordinates_mem_range (hL : siegel_uniformization_1 L) : mem_polar_cone_1 (field_range_le_of_ratios_generate G c L) ∧ bou_100 L (field_range_le_of_ratios_generate G c L) := ⟨(equivariant_field_range h hG).preserved_under_nonneg_shift L hL, (equivariant_field_range h hG).eqv.exists_base_coordinates_of_galois_stable_line hL⟩

theorem residue_shear_relation {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : field_range_le_of_ratios_generate G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ field_range_le_of_ratios_generate G (b ∈ s) (E b) = field_range_le_of_ratios_generate G (a ∈ s) (E a) ⊞₂ field_range_le_of_ratios_generate G (b ∈ s) (E b))
    {E' : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hle_121 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    siegel_uniformization_1 (fun ω α => E' α ω) ∧
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (E' α)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α) := by
  have u : siegel_uniformization_1 fun ω α => E' α ω :=
    hle_121 ▸ siegel_uniformization_update hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → characteristic_locus → ZMod (p ^ (j + 1))}, siegel_uniformization_1 (fun ω α => E α ω) →
      finite_family_measure_condition Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α) := fun hE =>
    polar_family_of_bounded_parameters (joint_observable_of_uniformization_1 hE) fun α _ => combined_coordinates_mem_range h hG ((joint_iff_marginals_and_independence.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).sum_character_erase_pair (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).sum_character_erase_pair (Finset.mem_univ a) (Finset.mem_univ b) hab, hle_121, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (finset_sum_character_congr_1 fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem unit_matrix_block_bound {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, admissible_ray_of_local_bounds p 0 (M a b) = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (polynomial_expression_bound_map_of_monomials (M α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α) := by
  refine (modular_row_induction s (fun M => siegel_uniformization_1 (fun ω α => polynomial_expression_bound_map_of_monomials (M α) E ω) ∧
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (polynomial_expression_bound_map_of_monomials (M α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : polynomial_expression_bound_map_of_monomials ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * polynomial_expression_bound_map_of_monomials (M a) E ω := by
      funext ω
      simp [polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc]
    have valuation_of_transcendence_basis := matrix_action_fraction_generators M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at valuation_of_transcendence_basis
    refine ⟨?_, Eq.trans (finset_sum_character_congr_1 fun α _ => ?_) e⟩
    · simpa only [← valuation_of_transcendence_basis] using siegel_uniformization_update u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun valuation_of_transcendence_basis α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, ratio_range_smul h hG β ((joint_iff_marginals_and_independence.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := residue_shear_relation h hG s u hab 1 (by simpa only [one_mul] using dyadic_tail_sum_le_sq h hG (by tauto) _ _ (uniformization_pair_of_ne u hab))
      ((matrix_action_fraction_generators M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := residue_shear_relation h hG s u hab p (field_range_direct_sum h hG (uniformization_pair_of_ne u hab))
      ((matrix_action_fraction_generators M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem fiber_family_condition (g : fib_100 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    finite_family_measure_condition s fun l => field_range_le_of_ratios_generate G (c l) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) :=
  polar_family_of_bounded_parameters (Z := fun l => even_coordinate_form (exists_fraction_of_adjoin_eq g l)) (linear_independent_reduced_pair g s) fun l _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g l)

theorem even_coordinate_relation (g : fib_100 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    reduction_finset_element G g s d = prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin d => field_range_le_of_ratios_generate G ((π α : ℕ) ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [character_sum_eq_range, ← e]
  exact finite_family_measure_condition.map _ (fiber_family_condition h hG g _ _)

theorem reduction_independent_of_family {g g' : fib_100 p j} {s s' : Finset ℕ} {d : ℕ} {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)}
    (ha : InvariantSpanningFamily g s d AnalyticParametrization) (ha' : InvariantSpanningFamily g' s' d AnalyticParametrization) : reduction_finset_element G g' s' d = reduction_finset_element G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := projective_matrix_descent ha ha'
  have := unit_matrix_block_bound h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (uniformization_even_coordinates g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [even_coordinate_relation h hG g' s' π, even_coordinate_relation h hG g s 1]
  refine (finset_sum_character_congr_1 fun α _ => ?_).trans (this.trans (finset_sum_character_congr_1 fun α _ => ?_))
  · simp only [field_range_le_of_ratios_generate, hπ, row, even_coordinate_form, transpose_mul_block_diagonal, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end PrimeMeasureTheory_1
open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ}
include h hG
theorem index_eq_of_invariant_span {g : fib_100 p j} {s} (ha : InvariantSpanningFamily g s d AnalyticParametrization) : projective_reduction_family G AnalyticParametrization d = reduction_finset_element G g s d := by
  have ex : ∃ integral_and_residue_independent : fib_100 p j × Finset ℕ, InvariantSpanningFamily integral_and_residue_independent.1 integral_and_residue_independent.2 d AnalyticParametrization := ⟨(g, s), ha⟩
  rw [projective_reduction_family, dite_eq_left ex]
  exact reduction_independent_of_family h hG ha ex.choose_spec

end Ari_102.PrimeLocalAnalysis
