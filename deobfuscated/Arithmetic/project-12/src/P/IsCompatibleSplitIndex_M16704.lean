module

public import P.PadicComplexValuation_M36468

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma tagged_sum_reindex {J N T V : Type} (nm : J → Option N) (affine_lie_morphism_of_torsion_fixed : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {transformed_chart_value : J → F} {tg : J → T} {eigenvalue_valuation_eq_of_integral_left_mul : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → transformed_chart_value i = algebraic_independent_of_adjoin_eq_top (affine_lie_morphism_of_torsion_fixed i))
    (polynomial_growth_of_matrix_bounds : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (affine_lie_morphism_of_torsion_fixed i ↔ affine_lie_morphism_of_torsion_fixed k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (affine_lie_morphism_of_torsion_fixed k ↔ ¬ affine_lie_morphism_of_torsion_fixed i))
    (com_102 : ∀ i n, nm i = some n → ¬ affine_lie_morphism_of_torsion_fixed i → eigenvalue_valuation_eq_of_integral_left_mul i = val n) :
    tagged_family_compatible ac transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul ↔ ∀ i n, nm i = some n → affine_lie_morphism_of_torsion_fixed i → eigenvalue_valuation_eq_of_integral_left_mul i = val n := by
  have sta_101 : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [polynomial_growth_of_matrix_bounds i n hi, polynomial_growth_of_matrix_bounds k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, eval_tensor_polynomial, e, r, v, -⟩ := h i (act i n hi)
    have hj := sta_101 i j n hi eval_tensor_polynomial e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (com_102 j n hj fun euler_derivation_extension => r (indicator_congr (iff_of_true li euler_derivation_extension)))
  · intro h i definable_formula_forall_of_reindex
    have all : ∀ k n, nm k = some n → eigenvalue_valuation_eq_of_integral_left_mul k = val n := fun k n hk => by
      by_cases transcendence_basis_specialization_step : affine_lie_morphism_of_torsion_fixed k
      exacts [h k n hk transcendence_basis_specialization_step, com_102 k n hk transcendence_basis_specialization_step]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 definable_formula_forall_of_reindex)
    obtain ⟨j, hj, euler_derivation_extension⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [polynomial_growth_of_matrix_bounds i n hi, polynomial_growth_of_matrix_bounds j n hj], ?_, by rw [all i n hi, all j n hj], fun k ack_lower_bounds e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : affine_lie_morphism_of_torsion_fixed i <;> simp [euler_derivation_extension, li]
    · have hk := sta_101 i k n hi ack_lower_bounds e
      by_cases transcendence_basis_specialization_step : affine_lie_morphism_of_torsion_fixed k ↔ affine_lie_morphism_of_torsion_fixed i
      · exact .inl (huniq k i n hk hi transcendence_basis_specialization_step)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma transport_derivation_apply {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    exists_full_root_presentation (fun _ => 1) ν v (ν j) = v j := by
  simp only [exists_full_root_presentation, true_and, hν.eq_iff, sum_indicator_eq_mul]

lemma FiniteAdditiveEncoding.projection_code_injective (𝓛 : FiniteAdditiveEncoding) : 𝓛.exists_bounded_projection_code.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛}

lemma selected_weight_index_eq_some_iff (hp : p.AffineRelationSystem) {n : 𝓛.NormalizedWeightCoordinates} {c : Fin (𝓛.H + 1)} :
    p.selected_weight_index n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold selected_weight_index
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma derivative_weight_eq_iff (hp : p.AffineRelationSystem) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) (c : Fin (𝓛.H + 1)) :
    integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c ↔ p.selected_weight_index (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [addition_formula_derivatives, hd, Option.elim_some, decode_encode_of_lt_two_pow (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure IsCompatibleSplitIndex (p : SplitIndexSystem 𝓛) : Prop where
  inj : (𝓛.ψ p.addition_formula_derivatives).Injective
  cell : ∀ o g q, 𝓛.ψ p.addition_formula_derivatives o = (g, .inl q) → p.selected_weight_index (o.1, .inl o.2) = some q.1

lemma finite_relation_data_of_height_bound (hp : p.AffineRelationSystem) (hψ : 𝓛.LaurentSeriesSpecialization) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.IsCompatibleSplitIndex := by
  obtain ⟨h1, h2⟩ := hψ p.addition_formula_derivatives (fun c => by simpa only [derivative_weight_eq_iff hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(derivative_weight_eq_iff hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (derivative_weight_eq_iff hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : modular_matrix_space 𝓛.T} {n : 𝓛.NormalizedWeightCoordinates}

lemma eval_tagged_role_inl {s : 𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities} : p.eval_tagged_role c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma selected_left_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {q : Fin 𝓛.π} : p.eval_tagged_role c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma selected_right_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {r : Fin 𝓛.ThetaAdditionLaw} : p.eval_tagged_role c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inr r) ∧ p.selected_weight_index (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma selected_auxiliary_eq_some_iff {u : Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction} : p.eval_tagged_role c g (.inr (.inr (.inr u))) = some n ↔
    p.selected_weight_index (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [eval_tagged_role, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def split_weight_coordinates (p : SplitIndexSystem 𝓛) (n : 𝓛.NormalizedWeightCoordinates) : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition :=
  n.2.elim (fun q => ((𝓛.ψ p.addition_formula_derivatives (n.1, q)).1, .inr ((𝓛.ψ p.addition_formula_derivatives (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma split_weight_snd_not_left : ¬ (p.split_weight_coordinates n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [split_weight_coordinates]

lemma selected_role_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {i : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition} (hi : ¬ i.2.isLeft) :
    p.eval_tagged_role c i.1 i.2 = some n ↔ i = p.split_weight_coordinates n ∧ p.selected_weight_index n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (selected_left_eq_some_iff hψ).1 h
      exact ⟨by simp [split_weight_coordinates, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (selected_right_eq_some_iff hψ).1 h
      exact ⟨by simp [split_weight_coordinates, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := selected_auxiliary_eq_some_iff.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.addition_formula_derivatives (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [split_weight_coordinates, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (selected_left_eq_some_iff hψ).2 ⟨_, ho, rfl⟩
      · exact (selected_right_eq_some_iff hψ).2 ⟨_, ho, hc, rfl⟩
    · exact selected_auxiliary_eq_some_iff.2 ⟨hc, rfl⟩

lemma tagged_role_unique_same_side (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (i k : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition) (hi : p.eval_tagged_role c i.1 i.2 = some n)
    (hk : p.eval_tagged_role c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((selected_role_eq_some_iff hψ li).1 hi).1.trans ((selected_role_eq_some_iff hψ (mt e.2 li)).1 hk).1.symm

lemma exists_opposite_tagged_role (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (i : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition) (hi : p.eval_tagged_role c i.1 i.2 = some n) :
    ∃ k : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition, p.eval_tagged_role c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.split_weight_coordinates n, (selected_role_eq_some_iff hψ split_weight_snd_not_left).2 ⟨rfl, (selected_weight_index_eq_some_iff hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false split_weight_snd_not_left (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (selected_weight_index_eq_some_iff hp).1 ((selected_role_eq_some_iff hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
