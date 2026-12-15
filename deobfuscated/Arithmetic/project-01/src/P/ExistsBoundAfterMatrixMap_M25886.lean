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

def SamePowerClasses (k₀ : Tag R) (W : SubobjectIntervalQuotient ρ.M A B) (W' : SubobjectIntervalQuotient ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_const_unit (ρ : MonotoneSubspacePair r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (mul_lower_le_error ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : SubobjectIntervalQuotient ρ.M A B} {W' : SubobjectIntervalQuotient ρ'.M A' B'}

namespace SamePowerClasses

theorem relation_eq_of_same_power_classes (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S') (h₀ : SamePowerClasses k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_le_5040, rfl⟩ := h₀
  rw [W.rel_read_eq ι _ _ h₁ h₂ h₃ h₄, W'.rel_read_eq ι _ _ h₁' h₂' h₃' h_le_5040,
    SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem ana_100 {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S') (h₀ : SamePowerClasses k₀ W W' ι T T') : SamePowerClasses k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_le_5040, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.subobject_pair_condition ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' h_le_5040, W'.subobject_pair_condition ι _ _ h₁' h₂' h₃' h_le_5040⟩

theorem log_quadratic_bound {S S' T T'} (h : SamePowerClasses k₀ W W' ι S S') (h₀ : SamePowerClasses k₀ W W' ι T T') : SamePowerClasses k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_le_5040, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.read_inf ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.read_inf ι _ _ h₁' h₂' h₃' h_le_5040⟩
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

theorem map (t : Matrix κ ι ℚ) {S S'} (h : SamePowerClasses k₀ W W' ι S S') : SamePowerClasses k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_const_unit, low_const_unit, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((map_monomial_1 t h₂).trans (map_pow_le_pow_1 t A)) (span_insert_one_pow_mono L.le),
    W.matrix_image_condition t X h₁ h₂⟩, le_sup_right, sup_le ((map_monomial_1 t h₂').trans (map_pow_le_pow_1 t A')) (span_insert_one_pow_mono L.le'),
    W'.matrix_image_condition t X' h₁' h₂'⟩

theorem same_power_classes_top : SamePowerClasses k₀ W W' Unit ⊤ ⊤ := by
  have hc := SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : FinitelyGeneratedRelAlgClosedBase C R} (σ : MonotoneSubspacePair s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [complementary_minor_eq_top_of_empty, inf_top_eq, int_102.Sub.map_one_1, low_const_unit, pow_unit_1, e, identity_matrix_constructions_eq, identity_minor_eq_power] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(pow_unit_1 B).le.trans L.le, (pow_unit_1 A).ge, (congrArg _ (pow_unit_1 A).symm).trans (W.read_pow_eq_top _)⟩,
    (pow_unit_1 B').le.trans L.le', (pow_unit_1 A').ge, (congrArg _ (pow_unit_1 A').symm).trans (W'.read_pow_eq_top _)⟩

theorem box_parametrization_bot (ι : Type) [Fintype ι] : SamePowerClasses k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.same_power_classes_top
  have e : ∀ (M : int_102.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (map_le_iff_le_comap_1.2 (matrix_preimage_zero _).ge)
  rwa [e, e] at h

theorem same_power_classes_finset_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, SamePowerClasses k₀ W W' ι (S j) (S' j)) : SamePowerClasses k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.box_parametrization_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).ana_100 ih

theorem exists_independent_test_columns (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, SamePowerClasses k₀ W W' Unit (U i) (U' i)) : SamePowerClasses k₀ W W' μ (exists_independent_test_columns q U) (exists_independent_test_columns q U') :=
  L.same_power_classes_finset_sup univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : SamePowerClasses k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.exists_independent_test_columns (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.same_power_classes_top
  rwa [identity_matrix_constructions_eq, identity_matrix_constructions_eq, identity_minor_eq_power, identity_minor_eq_power, mul_pow_factorization, mul_pow_factorization] at h

theorem exi_108 (t : Matrix κ ι ℚ) {T T'} (h : SamePowerClasses k₀ W W' κ T T') : SamePowerClasses k₀ W W' ι (T.exi_108 t) (T'.exi_108 t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.rel_read_eq ι _ _ (span_insert_one_pow_mono L.le) le_rfl h₁ h₂, e]; exact W.N.ree_100 le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.rel_read_eq ι _ _ (span_insert_one_pow_mono L.le') le_rfl h₁' h₂', e']; exact W'.N.ree_100 le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h_le_5040, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (map_le_iff_le_comap_1.1 ((map_pow_le_pow_1 t B).trans h₃)), inf_le_left, W.matrix_map_of_pow_le t Y h₃ h₄⟩,
    le_inf h₁' (map_le_iff_le_comap_1.1 ((map_pow_le_pow_1 t B').trans h₃')), inf_le_left, W'.matrix_map_of_pow_le t Y' h₃' h_le_5040⟩

theorem same_power_classes_finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, SamePowerClasses k₀ W W' ι (S j) (S' j)) : SamePowerClasses k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).log_quadratic_bound ih

theorem exists_complementary_rank_minor (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, SamePowerClasses k₀ W W' Unit (K k) (K' k)) : SamePowerClasses k₀ W W' μ (exists_complementary_rank_minor p K) (exists_complementary_rank_minor p K') :=
  L.same_power_classes_finset_inf univ fun k => L.exi_108 _ (h k)

theorem sum_bilinear_columns_mul_transpose {S S' T T'} (hS : SamePowerClasses k₀ W W' ι S S') (hT : SamePowerClasses k₀ W W' κ T T') :
    SamePowerClasses k₀ W W' (ι × κ) (S.sum_bilinear_columns_mul_transpose T) (S'.sum_bilinear_columns_mul_transpose T') := by
  rw [column_product_eq_inf, column_product_eq_inf]
  exact (L.same_power_classes_finset_inf univ fun _ => L.exi_108 _ hS).log_quadratic_bound (L.same_power_classes_finset_inf univ fun _ => L.exi_108 _ hT)

theorem relation_eq_of_same_power_classes {S S'} (h : SamePowerClasses k₀ W W' ι S S') : Fin_101.eta_100 S = Fin_101.eta_100 S' := by
  rw [Fin_101.eta_100, Fin_101.eta_100, h.relation_eq_of_same_power_classes L.hN (L.box_parametrization_bot ι)]

theorem exists_same_power_classes_generated {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', SamePowerClasses k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : GeneratedSubspace 𝒰 ι S) :
    ∃ S', SamePowerClasses k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = FiniteConfigurations.exists_independent_test_columns q U') ∨ ∃ p, S' = FiniteConfigurations.exists_complementary_rank_minor p U') := by
  obtain ⟨κ, _, U, hU, complex_function_pairing⟩ := exists_subspace_presentation hS
  have : ∀ k, ∃ U', SamePowerClasses k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.same_power_classes_top, ht⟩
    · exact ⟨⊥, h ▸ L.box_parametrization_bot Unit, hb⟩
  choose U' hU' hQ using this
  rcases complex_function_pairing with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.exists_independent_test_columns q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.exists_complementary_rank_minor p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end ScaledFiltrationCompatibility

theorem local_height_comparison_1 (ρ : MonotoneSubspacePair r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.mat_100 k₀ γ c b ∧ ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.is_glb_ray_sup k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.is_glb_ray_sup k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem ScaledFiltrationCompatibility.mat_100 {γ : ℝ → C} {c : ℝ} (L : ScaledFiltrationCompatibility ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    SamePowerClasses k₀ W W' Unit (W.read Unit (ρ.mat_100 k₀ γ c b)) (W'.read Unit (ρ'.mat_100 k₀ γ c b)) := by
  refine ⟨_, _, ρ.local_scale_comparison ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [pow_unit_1]
  · rw [L.hB]; exact (local_height_comparison_1 ρ k₀ γ c b).1
  · rw [L.hA]; exact (local_height_comparison_1 ρ k₀ γ c b).2
  · rw [L.hB']; exact (local_height_comparison_1 ρ' k₀ γ c b).1
  · rw [L.hA']; exact (local_height_comparison_1 ρ' k₀ γ c b).2

end Ari_102.FiniteConfigurations.MatrixSpans
