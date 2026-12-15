module

public import P.NormKroneckerEqMul_M36827

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub MonotoneSubspacePair

variable {C R : Type} {r r' : FinitelyGeneratedRelAlgClosedBase C R} {ρ : MonotoneSubspacePair r} {ρ' : MonotoneSubspacePair r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def SamePowerClasses (k₀ : Tag R) (W : SubobjectIntervalQuotient ρ.M A B) (W' : SubobjectIntervalQuotient ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_const_unit (ρ : MonotoneSubspacePair r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [MonotoneSubspacePair.low]

private theorem eq_upper_power_of_read_top {M : CompleteStrictRank.{0} ℚ} {A B : M.toint_102.Sub Unit} (W : SubobjectIntervalQuotient M A B) (hBA : B ≤ A)
    {Z : M.toint_102.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.rel_read_eq ι _ _ (int_102.Sub.span_insert_one_pow_mono hBA) le_rfl hB hA, W.read_pow_eq_top, h]
    exact W.N.ree_100 le_rfl

variable {W : SubobjectIntervalQuotient ρ.M A B} {W' : SubobjectIntervalQuotient ρ'.M A' B'}

namespace SamePowerClasses

theorem relation_eq_of_same_power_classes (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S')
    (h₀ : SamePowerClasses k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.rel_read_eq _ _ _ hB hA hC hD, W'.rel_read_eq _ _ _ hB' hA' hC' hD',
    hX.subspace_comparison_of_norm_scaling (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem ana_100 {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S') (h₀ : SamePowerClasses k₀ W W' ι T T') :
    SamePowerClasses k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.subobject_pair_condition _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.subobject_pair_condition _ _ _ hB' hA' hC' hD'⟩

theorem log_quadratic_bound {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S') (h₀ : SamePowerClasses k₀ W W' ι T T') :
    SamePowerClasses k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.read_inf _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.read_inf _ _ _ hB' hA' hC' hD'⟩
end SamePowerClasses

structure ScaledFiltrationCompatibility (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace ScaledFiltrationCompatibility
variable {c₀ : Tag C} (L : ScaledFiltrationCompatibility c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : SamePowerClasses k₀ W W' ι S S') :
    SamePowerClasses k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [low_const_unit, low_const_unit, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((map_monomial_1 t hA).trans (map_pow_le_pow_1 t A))
    (int_102.Sub.span_insert_one_pow_mono L.le), W.matrix_image_condition t X hB hA⟩, le_sup_right,
    sup_le ((map_monomial_1 t hA').trans (map_pow_le_pow_1 t A')) (int_102.Sub.span_insert_one_pow_mono L.le'),
    W'.matrix_image_condition t X' hB' hA'⟩

theorem same_power_classes_top : SamePowerClasses k₀ W W' Unit ⊤ ⊤ := by
  have e := SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [complementary_minor_eq_top_of_empty, inf_top_eq, identity_matrix_constructions_eq, Function.comp_def, identity_minor_eq_power, pow_unit_1,
    int_102.Sub.map_one_1, low_const_unit] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.read_pow_eq_top Unit
  have h' := W'.read_pow_eq_top Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [pow_unit_1, L.le, L.le', le_rfl]

theorem box_parametrization_bot (ι : Type) [Fintype ι] : SamePowerClasses k₀ W W' ι ⊥ ⊥ := by
  simpa only [map_zero_matrix] using L.map (0 : Matrix ι Unit ℚ) L.same_power_classes_top

theorem same_power_classes_finset_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, SamePowerClasses k₀ W W' ι (S j) (S' j)) : SamePowerClasses k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.box_parametrization_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).ana_100 ih

theorem exists_independent_test_columns (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, SamePowerClasses k₀ W W' Unit (U i) (U' i)) : SamePowerClasses k₀ W W' μ (exists_independent_test_columns q U) (exists_independent_test_columns q U') :=
  L.same_power_classes_finset_sup _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : SamePowerClasses k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [identity_matrix_constructions_eq, identity_minor_eq_power, mul_pow_factorization] using L.exists_independent_test_columns (1 : Matrix ι ι ℚ) fun _ => L.same_power_classes_top

theorem exi_108 (t : Matrix κ ι ℚ) {T T'} (h : SamePowerClasses k₀ W W' κ T T') :
    SamePowerClasses k₀ W W' ι (T.exi_108 t) (T'.exi_108 t) := by
  obtain ⟨Z, Z', int_109, ⟨h_le_7942, h_mem_405, h_loc_16244⟩, h_arg_12618, h_arg_14114, h_arg_12418⟩ := L.top ι
  obtain rfl := eq_upper_power_of_read_top W L.le h_le_7942 h_mem_405 h_loc_16244
  obtain rfl := eq_upper_power_of_read_top W' L.le' h_arg_12618 h_arg_14114 h_arg_12418
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, int_109.comap t hY, ⟨le_inf h_le_7942 (map_le_iff_le_comap_1.1 ((map_pow_le_pow_1 t B).trans hB)),
    inf_le_left, W.matrix_map_of_pow_le t Y hB hA⟩, le_inf h_arg_12618 (map_le_iff_le_comap_1.1
    ((map_pow_le_pow_1 t B').trans hB')), inf_le_left, W'.matrix_map_of_pow_le t Y' hB' hA'⟩

theorem same_power_classes_finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, SamePowerClasses k₀ W W' ι (S j) (S' j)) : SamePowerClasses k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).log_quadratic_bound ih

theorem exists_complementary_rank_minor (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, SamePowerClasses k₀ W W' Unit (K k) (K' k)) : SamePowerClasses k₀ W W' μ (exists_complementary_rank_minor p K) (exists_complementary_rank_minor p K') :=
  L.same_power_classes_finset_inf _ fun k => L.exi_108 _ (h k)

theorem sum_bilinear_columns_mul_transpose {S S' T T'} (hS : SamePowerClasses k₀ W W' ι S S') (hT : SamePowerClasses k₀ W W' κ T T') :
    SamePowerClasses k₀ W W' (ι × κ) (S.sum_bilinear_columns_mul_transpose T) (S'.sum_bilinear_columns_mul_transpose T') := by
  rw [column_product_eq_inf, column_product_eq_inf]
  exact (L.same_power_classes_finset_inf _ fun _ => L.exi_108 _ hS).log_quadratic_bound (L.same_power_classes_finset_inf _ fun _ => L.exi_108 _ hT)

theorem relation_eq_of_same_power_classes {S S'} (h : SamePowerClasses k₀ W W' ι S S') : Fin_101.eta_100 S = Fin_101.eta_100 S' := by
  rw [Fin_101.eta_100, Fin_101.eta_100, SamePowerClasses.relation_eq_of_same_power_classes L.hN h (L.box_parametrization_bot ι)]

theorem exists_same_power_classes_generated {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', SamePowerClasses k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : GeneratedSubspace 𝒰 ι S) :
    ∃ S', SamePowerClasses k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = FiniteConfigurations.exists_independent_test_columns q U') ∨ ∃ p, S' = FiniteConfigurations.exists_complementary_rank_minor p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := exists_subspace_presentation hS
  have curve_field_twist_criterion : ∀ k, ∃ U', SamePowerClasses k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.same_power_classes_top, ht⟩, ⟨⊥, by rw [h]; exact L.box_parametrization_bot Unit, hb⟩]
  choose U' hU' hQ using curve_field_twist_criterion
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.exists_independent_test_columns q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.exists_complementary_rank_minor p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end ScaledFiltrationCompatibility

theorem local_height_comparison_1 (ρ : MonotoneSubspacePair r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.mat_100 k₀ γ c b ∧ ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := is_glb_ray_sup ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem ScaledFiltrationCompatibility.mat_100 {γ : ℝ → C} {c : ℝ} (L : ScaledFiltrationCompatibility ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    SamePowerClasses k₀ W W' Unit (W.read Unit (ρ.mat_100 k₀ γ c b)) (W'.read Unit (ρ'.mat_100 k₀ γ c b)) := by
  have h := local_height_comparison_1 ρ k₀ γ c b
  have h' := local_height_comparison_1 ρ' k₀ γ c b
  refine ⟨_, _, local_scale_comparison ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [pow_unit_1, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end Ari_102.FiniteConfigurations.MatrixSpans
