module

public import P.ExistsMultipleOfEigenvalueMem_M09304
public import P.FinsetSumCharacterCongr_M90102

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1 (finite_family_measure_condition finset_sum_character_congr_1 polar_family_of_bounded_parameters)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition (map)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1.finite_family_measure_condition
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (prime_condition_of_surjective modular_row_induction joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeMeasureTheory_1
open _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureTheory_1

def field_range_le_of_ratios_generate (G : ReductionCompatible W j) (c : Prop) [Decidable c] : ReductionCompatible W (j + 1) :=
  fun L => if c then reduction_compatible_succ G L else G.up (j + 1) L

theorem character_sum_eq_range (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) (d : ℕ) :
    reduction_finset_element G g s d = prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => field_range_le_of_ratios_generate G (l ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := rfl

theorem conditional_eq_of_true (G : ReductionCompatible W j) {c : Prop} [Decidable c] (hc : c) : field_range_le_of_ratios_generate G c = reduction_compatible_succ G :=
  funext fun _ => by simp [field_range_le_of_ratios_generate, hc]

theorem conditional_lift_of_not (G : ReductionCompatible W j) {c : Prop} [Decidable c] (hc : ¬c) : field_range_le_of_ratios_generate G c = G.up (j + 1) :=
  funext fun _ => by simp [field_range_le_of_ratios_generate, hc]

theorem siegel_uniformization_of_fibre (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := uniformization_of_reduction_ne_zero (reduce_fiber_coordinate_ne_zero g l)

theorem linear_independent_reduced_pair (g : fib_100 p j) (s : Finset ℕ) : joint_observable_condition fun i : s => even_coordinate_form (exists_fraction_of_adjoin_eq g i) :=
  (joint_iff_marginals_and_independence.1 (uniformization_even_coordinates g (Function.Embedding.subtype (· ∈ s)))).2

theorem joint_observable_of_uniformization_1 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : joint_observable_condition fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (joint_iff_marginals_and_independence.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem uniformization_pair_of_ne {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → characteristic_locus → Γ} (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    siegel_uniformization_1 (exi_114 (E a) (E b)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem siegel_uniformization_update {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    siegel_uniformization_1 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have eva_108 : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w eva_108 (by simpa [F] using congrFun hvw i)
    · exact eva_108 i hi
  convert hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem box_add_multiple {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (characteristic_locus → Γ) → W.M.F} (hxy : Le x y)
    {L L' : characteristic_locus → Γ} (hL : siegel_uniformization_1 (exi_114 L L')) (k : ℕ) :
    MetricCone.box (x fun ω => L ω + k * L' ω) (y L') = MetricCone.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : siegel_uniformization_1 (exi_114 (fun ω => L ω + k * L' ω) L') := hL.comp (uniform_fibers_of_equiv
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem transpose_mul_block_diagonal {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    gram_form_eq_quadratic_of_sum q ι (∑ β, c β • a β) = polynomial_expression_bound_map_of_monomials c fun β => gram_form_eq_quadratic_of_sum q ι (a β) := by
  funext ω
  simp only [gram_form_eq_quadratic_of_sum, polynomial_expression_bound_map_of_monomials]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem matrix_action_fraction_generators {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → characteristic_locus → R) (a : σ) (r : σ → R) :
    (fun α => polynomial_expression_bound_map_of_monomials (M.updateRow a r α) E) = Function.update (fun α => polynomial_expression_bound_map_of_monomials (M α) E) a (polynomial_expression_bound_map_of_monomials r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : characteristic_locus → ZMod (p ^ (j + 1))}

include h hG

theorem equivariant_field_range : EquivariantFiltrationAssignment (field_range_le_of_ratios_generate G c) :=
  if hc : c then conditional_eq_of_true G hc ▸ hG.filtration_assignment_equivariant h else conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h (Nat.le_succ j)).1

theorem ratio_range_smul (β : (ZMod (p ^ (j + 1)))ˣ) (hL : siegel_uniformization_1 L) :
    field_range_le_of_ratios_generate G c (fun ω => β * L ω) = field_range_le_of_ratios_generate G c L :=
  if hc : c then conditional_eq_of_true G hc ▸ hG.valuation_eval_eq_one h β hL
  else conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h (Nat.le_succ j)).2.2.2.1 β L hL

theorem dyadic_tail_sum_le_sq (hc : c → c') : Le (field_range_le_of_ratios_generate G c) (field_range_le_of_ratios_generate G c') := by
  by_cases h1 : c
  · rw [conditional_eq_of_true G h1, conditional_eq_of_true G (hc h1)]; exact hG.le_refl_2 h
  · rw [conditional_lift_of_not G h1]
    by_cases h2 : c'
    · rw [conditional_eq_of_true G h2]; exact hG.up_le_1
    · rw [conditional_lift_of_not G h2]; exact (hG.lifted_filtration_properties h (Nat.le_succ j)).2.1

theorem field_range_le_valuation_condition : Le (field_range_le_of_ratios_generate G c) (witt_lift_matrix_condition W) :=
  if hc : c then conditional_eq_of_true G hc ▸ hG.measure_le_matrix_condition h else conditional_lift_of_not G hc ▸ (hG.lifted_filtration_properties h (Nat.le_succ j)).2.2.1

theorem field_range_direct_sum (hL : siegel_uniformization_1 (exi_114 L L')) :
    field_range_le_of_ratios_generate G c (fun ω => L ω + p * L' ω) ⊞₂ field_range_le_of_ratios_generate G c' L' = field_range_le_of_ratios_generate G c L ⊞₂ field_range_le_of_ratios_generate G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact box_add_multiple (dyadic_tail_sum_le_sq h hG (fun _ => hd)) hL p
    · rw [conditional_eq_of_true G hc, conditional_lift_of_not G hd]; exact hG.add_prime_mul_boxplus_up h hL
  · exact box_add_multiple (dyadic_tail_sum_le_sq h hG (fun e => absurd e hc)) hL p

theorem combined_coordinates_mem_range (hL : siegel_uniformization_1 L) : mem_polar_cone_1 (field_range_le_of_ratios_generate G c L) ∧ bou_100 L (field_range_le_of_ratios_generate G c L) :=
  ⟨(equivariant_field_range h hG).preserved_under_nonneg_shift L hL, fun g hg => by rw [(equivariant_field_range h hG).eqv g L hL, hg]⟩

theorem residue_shear_relation {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : field_range_le_of_ratios_generate G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ field_range_le_of_ratios_generate G (b ∈ s) (E b) =
      field_range_le_of_ratios_generate G (a ∈ s) (E a) ⊞₂ field_range_le_of_ratios_generate G (b ∈ s) (E b))
    {E' : σ → characteristic_locus → ZMod (p ^ (j + 1))}
    (hle_121 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    siegel_uniformization_1 (fun ω α => E' α ω) ∧
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (E' α)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α) := by
  have hU : siegel_uniformization_1 (fun ω α => E' α ω) := hle_121 ▸ siegel_uniformization_update hE a (fun v => v a + m * v b)
    fun v w eva_108 hvw => add_right_cancel (eva_108 b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → characteristic_locus → _}, (siegel_uniformization_1 fun ω α => F α ω) →
      finite_family_measure_condition Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (F α) := fun hF =>
    polar_family_of_bounded_parameters (joint_observable_of_uniformization_1 hF) fun i _ => combined_coordinates_mem_range h hG ((joint_iff_marginals_and_independence.1 hF).1 i)
  rw [(fl hU).sum_character_erase_pair (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).sum_character_erase_pair (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst hle_121
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact finset_sum_character_congr_1 fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem unit_matrix_block_bound {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, admissible_ray_of_local_bounds p 0 (M a b) = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (polynomial_expression_bound_map_of_monomials (M α) E)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α) := by
  have generators_add_eq_box : ∀ a b, polynomial_expression_bound_map_of_monomials (a + b) E = fun ω => polynomial_expression_bound_map_of_monomials a E ω + polynomial_expression_bound_map_of_monomials b E ω :=
    fun a b => funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib]
  have linear_fraction_generators_smul : ∀ t (a : σ → _), polynomial_expression_bound_map_of_monomials (t • a) E = fun ω => t * polynomial_expression_bound_map_of_monomials a E ω :=
    fun t a => funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => polynomial_expression_bound_map_of_monomials (g.updateRow l r β) E ω) = polynomial_expression_bound_map_of_monomials (g l) E ω),
      (siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g.updateRow l r α) E ω) → siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω := by
    intro g l r φ hφ hw hn
    convert siegel_uniformization_update hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have analytic_differentiability_13 : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (M α) E ω := by
    convert hE.comp (uniform_fibers_of_equiv (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine modular_row_induction s (fun g => (siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω) →
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => field_range_le_of_ratios_generate G (α ∈ s) (polynomial_expression_bound_map_of_monomials (g α) E)) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun α => field_range_le_of_ratios_generate G (α ∈ s) (E α))
    (fun _ => finset_sum_character_congr_1 fun α _ => by
      rw [show polynomial_expression_bound_map_of_monomials ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs analytic_differentiability_13
  · intro g l β ih hn
    have hp : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [linear_fraction_generators_smul]) hn
    rw [← ih hp]
    refine finset_sum_character_congr_1 fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, linear_fraction_generators_smul]; exact ratio_range_smul h hG β ((joint_iff_marginals_and_independence.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' h_mem_1036 ih hn
    have hp : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w wed_100 hvw => sub_left_inj.1 (wed_100 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, generators_add_eq_box]) hn
    rw [← ih hp]
    refine (residue_shear_relation h hG s hp hll' 1 ?_ ?_).2
    · have hle := dyadic_tail_sum_le_sq h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (uniformization_pair_of_ne hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, generators_add_eq_box, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w wed_100 hvw => sub_left_inj.1 (wed_100 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, generators_add_eq_box, linear_fraction_generators_smul]) hn
    rw [← ih hp]
    refine (residue_shear_relation h hG s hp hll' p (field_range_direct_sum h hG (uniformization_pair_of_ne hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, generators_add_eq_box, linear_fraction_generators_smul, Matrix.updateRow_ne]

theorem fiber_family_condition (g : fib_100 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    finite_family_measure_condition s fun l => field_range_le_of_ratios_generate G (c l) (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) :=
  polar_family_of_bounded_parameters (linear_independent_reduced_pair g s) fun i _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i)

theorem even_coordinate_relation (g : fib_100 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    reduction_finset_element G g s d = prime_power_fiber_scaling_finset_sum Finset.univ fun α : Fin d => field_range_le_of_ratios_generate G ((π α : ℕ) ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g (π α))) := by
  have hfl : finite_family_measure_condition Finset.univ fun α : Fin d => field_range_le_of_ratios_generate G ((α : ℕ) ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g α)) :=
    polar_family_of_bounded_parameters (joint_observable_of_uniformization_1 (uniformization_even_coordinates g Fin.valEmbedding)) fun i _ => combined_coordinates_mem_range h hG (siegel_uniformization_of_fibre g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [character_sum_eq_range, hr, finite_family_measure_condition.map _ (fiber_family_condition h hG g _ (· ∈ s))]
  have e := finite_family_measure_condition.map (s := Finset.univ)
    (u := fun α : Fin d => field_range_le_of_ratios_generate G ((α : ℕ) ∈ s) (even_coordinate_form (exists_fraction_of_adjoin_eq g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem reduction_independent_of_family {g g' : fib_100 p j} {s s' : Finset ℕ} {d : ℕ} {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)}
    (ha : InvariantSpanningFamily g s d AnalyticParametrization) (ha' : InvariantSpanningFamily g' s' d AnalyticParametrization) : reduction_finset_element G g' s' d = reduction_finset_element G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := projective_matrix_descent ha ha'
  have hU := uniformization_even_coordinates g (Fin.valEmbedding (n := d))
  rw [even_coordinate_relation h hG g' s' π, even_coordinate_relation h hG g s (Equiv.refl _)]
  have key := unit_matrix_block_bound h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (finset_sum_character_congr_1 fun α _ => ?_).trans (key.trans (finset_sum_character_congr_1 fun α _ => ?_))
  · rw [hfr α]; simp only [even_coordinate_form, transpose_mul_block_diagonal]; simp [field_range_le_of_ratios_generate, hπ α]
  · simp [field_range_le_of_ratios_generate]; congr

end PrimeMeasureTheory_1

open PrimeMeasureTheory_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d : ℕ}

include h hG

theorem index_eq_of_invariant_span {g : fib_100 p j} {s} (ha : InvariantSpanningFamily g s d AnalyticParametrization) : projective_reduction_family G AnalyticParametrization d = reduction_finset_element G g s d := by
  rw [projective_reduction_family, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact PrimeMeasureTheory_1.reduction_independent_of_family h hG ha
    (Exists.choose_spec (p := fun integral_and_residue_independent : fib_100 p j × Finset ℕ => InvariantSpanningFamily integral_and_residue_independent.1 integral_and_residue_independent.2 d AnalyticParametrization) ⟨(g, s), ha⟩)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
