module

public import P.ExistsFractionOfAdjoinEq_M48059

import P.UniformCriterionIffCongruent_M12953

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (renaming_of_fixed_complement uniformizations_equivalent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (depends_on_of_support_subset_range permute_prime_index coordinatewise_perm lie_representation_support_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

variable {q : ℕ} {Γ Δ : Type}

private theorem coordinate_eq_iff {hq : 2 ≤ q} {l : ℕ} {ω ω' : characteristic_locus} :
    exists_geometric_bound_of_generators q l ω = exists_geometric_bound_of_generators q l ω' ↔ ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq q l) := by
  have lt : ∀ ω : characteristic_locus, (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) < q := fun ω =>
    (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem reindex_mul (g g' : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * g') Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g' Z) := rfl

theorem factorial_exp_bound_inj {a b : ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q a = sum_sq_norm_inner_matrix_mul_vec_eq q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem even_embedding_ne_scale_embedding (a b : ℕ) : even_embedding a ≠ scale_embedding b := by change 2 * a ≠ 2 * b + 1; omega

theorem mem_index_set_iff {ι : ℕ ↪ ℕ} {d : ℕ} {n : prime_measure_index} :
    n ∈ prime_measure_indices q ι d ↔ ∃ l < d, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) = n := by
  simp [prime_measure_indices, Finset.mem_image, Finset.mem_range]

theorem factorial_exp_not_mem_even_indices (d l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) ∉ prime_measure_indices q even_embedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_index_set_iff.1 h; exact even_embedding_ne_scale_embedding m l (factorial_exp_bound_inj.1 e)

private theorem even_embedding_not_mem_indices (d l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) ∉ prime_measure_indices q scale_embedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_index_set_iff.1 h; exact even_embedding_ne_scale_embedding l m (factorial_exp_bound_inj.1 e).symm

theorem disjoint_of_disjoint_embedding_ranges {ι : ℕ ↪ ℕ} {I : Finset prime_measure_index} (h : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (prime_measure_indices q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := mem_index_set_iff.1 hn; exact h l

theorem disjoint_prime_measure_indices (d d' : ℕ) : Disjoint (prime_measure_indices q even_embedding d) (prime_measure_indices q scale_embedding d') :=
  disjoint_of_disjoint_embedding_ranges (fun l => factorial_exp_not_mem_even_indices d l) d'

theorem depends_on_local_coordinates {I : Finset prime_measure_index} {l : ℕ} (h : sum_sq_norm_inner_matrix_mul_vec_eq q l ∈ I) : DependsOn (exists_geometric_bound_of_generators q l)
    (I : Set prime_measure_index) :=
  fun _ _ e => by simp only [exists_geometric_bound_of_generators, e _ h]

theorem eq_of_reindex_eq (hq : 2 ≤ q) {g g' : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q l = n ∧ prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = prime_power_lift_condition_reindex g' (exists_geometric_bound_of_generators q l)) : g = g' := by
  have off : ∀ {k : residue_coordinate_space}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.reindex_eq_self_of_depends_on hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : characteristic_locus => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (coordinate_eq_iff (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem gram_form_apply_eq_sum {ι : ℕ ↪ ℕ} {g : residue_coordinate_space} {a : ℕ →₀ ZMod q} {f : ℕ → characteristic_locus → ZMod q}
    (h : ∀ l ∈ a.support, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q (ι l)) = f l) :
    prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * exists_geometric_bound_of_generators q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem finite_group_coordinate_comparison [Fintype Γ] [Fintype Δ] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 (exi_114 B A) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.prodComm Γ Δ)

theorem siegel_uniformization_unit_shear [Fintype Γ] [AddCommGroup Γ] {A B : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 A B)) :
    siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) B) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem uniformizations_equivalent [Fintype Γ] {A B : characteristic_locus → Γ} (hA : siegel_uniformization_1 A) (hB : siegel_uniformization_1 B) : residue_families_compatible A B :=
  FiniteMeasureModels.uniformizations_equivalent hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset prime_measure_index :=
  (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) ∪ s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)

theorem mem_paired_span_iff {s : Finset ℕ} {n : prime_measure_index} :
    n ∈ both q s ↔ ∃ l ∈ s, sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) = n ∨ sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem generator_bound_rename {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) {l : ℕ}
    (h : sum_sq_norm_inner_matrix_mul_vec_eq q l ∉ I) :
    prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = exists_geometric_bound_of_generators q l :=
  Renaming.reindex_eq_self_of_depends_on hg (Finset.disjoint_singleton_right.2 h)
      (depends_on_local_coordinates (Finset.mem_singleton_self _))

private theorem prime_indices_sandwich (d : ℕ) :
    prime_measure_indices q even_embedding d ⊆ both q (Finset.range d) ∧ prime_measure_indices q scale_embedding d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := mem_index_set_iff.1 hn <;>
    exact mem_paired_span_iff.2 ⟨l, by simpa using hl, by simp⟩

def is_admissible_residue_configuration (q : ℕ) (s : Finset ℕ) (σ : residue_coordinate_space) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators q (even_embedding l)) = (fun ω => exists_geometric_bound_of_generators q (even_embedding l) ω + exists_geometric_bound_of_generators q (scale_embedding l) ω) ∧
    prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators q (scale_embedding l)) = exists_geometric_bound_of_generators q (scale_embedding l)

theorem admissible_residue_configuration_iff {p j d : ℕ} {σ : residue_coordinate_space} :
    WeightedTriangularSubstitution p j d σ ↔ is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ := by
  have e : prime_measure_indices (p ^ (j + 1)) even_embedding d ∪ prime_measure_indices (p ^ (j + 1)) scale_embedding d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, mem_index_set_iff, mem_paired_span_iff, Finset.mem_range]; grind
  simp only [WeightedTriangularSubstitution, is_admissible_residue_configuration, e, Finset.mem_range]

theorem scaled_embedding_family_bound [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    siegel_uniformization_1 (exi_114 (fun ω (l : s) => exists_geometric_bound_of_generators q (even_embedding l) ω) fun ω (l : s) => exists_geometric_bound_of_generators q (scale_embedding l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => even_embedding l) fun l => scale_embedding l,
    (even_embedding.injective.comp Subtype.val_injective).sumElim (scale_embedding.injective.comp Subtype.val_injective)
      fun a b => even_embedding_ne_scale_embedding a b⟩
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv (uniformization_row_sum hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def sum_range_double_even_odd (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem double_even_odd_eq_sum_single {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    sum_range_double_even_odd q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [sum_range_double_even_odd]

private theorem even_odd_map_sq_zero {s : Finset ℕ} (x : ℕ →₀ ZMod q) : sum_range_double_even_odd q s (sum_range_double_even_odd q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [double_even_odd_eq_sum_single, h]

private theorem even_sum_single_eq_zero {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    sum_range_double_even_odd q s (Finsupp.single m 1) = 0 := by
  rw [double_even_odd_eq_sum_single]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem even_odd_map_single {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    sum_range_double_even_odd q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [double_even_odd_eq_sum_single,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def even_odd_transvection (q : ℕ) (s : Finset ℕ) : finitary_linear_group (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + sum_range_double_even_odd q s) (1 - sum_range_double_even_odd q s)
    (LinearMap.ext fun x => by simp [even_odd_map_sq_zero]) (LinearMap.ext fun x => by simp [even_odd_map_sq_zero]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [even_sum_single_eq_zero h]⟩⟩

private theorem even_odd_transvection_apply {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (even_odd_transvection q s).1 x = x + sum_range_double_even_odd q s x := rfl

theorem exists_admissible_residue_config [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, is_admissible_residue_configuration q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := even_odd_transvection q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, exists_geometric_bound_of_generators q m = gram_form_eq_quadratic_of_sum q ι (Finsupp.single m 1) := fun m => (gram_single_eq ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [even_odd_transvection_apply, even_sum_single_eq_zero fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [even_odd_transvection_apply, even_odd_map_single hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [even_odd_transvection_apply, even_sum_single_eq_zero (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => sum_sq_norm_inner_matrix_mul_vec_eq q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨lie_representation_of_adjoint_generation q ι g, Renaming.mono (lie_representation_support_bound ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (even_embedding l), residue_coordinate_equivariance ι hq, show even_embedding l = 2 * l from rfl, even_odd_transvection_apply,
      even_odd_map_single hl, form_add_period,
      gram_single_eq, gram_single_eq]
    rfl
  · rw [hc (scale_embedding l), residue_coordinate_equivariance ι hq, show scale_embedding l = 2 * l + 1 from rfl, even_odd_transvection_apply,
      even_sum_single_eq_zero (m := 2 * l + 1) fun l' _ => by omega, add_zero, gram_single_eq]

namespace is_admissible_residue_configuration

variable {s t : Finset ℕ} {σ σ' : residue_coordinate_space}

theorem gram_form_decomposition (h : is_admissible_residue_configuration q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum q even_embedding a) = fun ω => gram_form_eq_quadratic_of_sum q even_embedding a ω + gram_form_eq_quadratic_of_sum q scale_embedding a ω := by
  funext ω
  simp only [prime_power_lift_condition_reindex, Function.comp, gram_form_eq_quadratic_of_sum, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem scale_gram_form_invariant (h : is_admissible_residue_configuration q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum q scale_embedding a) = gram_form_eq_quadratic_of_sum q scale_embedding a := by
  funext ω
  simp only [prime_power_lift_condition_reindex, Function.comp, gram_form_eq_quadratic_of_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end is_admissible_residue_configuration

theorem reindex_embedded_generator (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : finitary_linear_group (ZMod q)) (l : ℕ) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q ι g) (exists_geometric_bound_of_generators q (ι l)) = gram_form_eq_quadratic_of_sum q ι (g.1 (Finsupp.single l 1)) := by
  rw [← gram_single_eq ι l, residue_coordinate_equivariance ι hq]

theorem is_admissible_residue_configuration.commute_local_parameter_pow (hq : 2 ≤ q) {d : ℕ} {σ : residue_coordinate_space} (h : is_admissible_residue_configuration q (Finset.range d) σ)
    {g : finitary_linear_group (ZMod q)}
    (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : σ * (lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g) = lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g * σ := by
  have hE := renaming_of_generated_algebra even_embedding hq hg
  have hO := renaming_of_generated_algebra scale_embedding hq hg
  have h_loc_13780 : ∀ l, prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q scale_embedding g) (exists_geometric_bound_of_generators q (even_embedding l)) = exists_geometric_bound_of_generators q (even_embedding l) :=
    fun l => generator_bound_rename hO (even_embedding_not_mem_indices d l)
  have h_loc_14601 : ∀ l, prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q even_embedding g) (exists_geometric_bound_of_generators q (scale_embedding l)) = exists_geometric_bound_of_generators q (scale_embedding l) :=
    fun l => generator_bound_rename hE (factorial_exp_not_mem_even_indices d l)
  have h_lt_200 : ∀ l < d, prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q even_embedding g) (gram_form_eq_quadratic_of_sum q scale_embedding (g.1 (Finsupp.single l 1))) =
      gram_form_eq_quadratic_of_sum q scale_embedding (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.reindex_eq_self_of_depends_on hE (disjoint_prime_measure_indices d d) (depends_on_of_support_subset_range scale_embedding (hg.2 l hl))
  have sub := prime_indices_sandwich (q := q) d
  have h_loc_4723 := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine eq_of_reindex_eq hq (Renaming.mul h.1 h_loc_4723) (Renaming.mul h_loc_4723 h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := mem_paired_span_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [reindex_mul] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : residue_coordinate_space) (Z Z' : characteristic_locus → ZMod q),
        prime_power_lift_condition_reindex k (fun ω => Z ω + Z' ω) = fun ω => prime_power_lift_condition_reindex k Z ω + prime_power_lift_condition_reindex k Z' ω :=
      fun _ _ _ => rfl
    rw [h_loc_13780, reindex_embedded_generator hq, h.gram_form_decomposition (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, h_loc_13780, reindex_embedded_generator
        hq, reindex_embedded_generator hq,
      h_lt_200 l hl']
  · rw [reindex_embedded_generator hq, h_lt_200 l hl', h.scale_gram_form_invariant (hg.2 l hl'), (h.2 l hl).2, reindex_embedded_generator hq,
      h_lt_200 l hl']

def flat_condition_transpose (q d : ℕ) (n : prime_measure_index) : prime_measure_index :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem transpose_even_embedding {d l : ℕ} (h : l < d) : flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) = sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) := by
  simp only [flat_condition_transpose, sum_sq_norm_inner_matrix_mul_vec_eq, show even_embedding l = 2 * l from rfl, show scale_embedding l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem scale_embedding_eq_even_embedding {d l : ℕ} (h : l < d) : flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)) = sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) := by
  simp only [flat_condition_transpose, sum_sq_norm_inner_matrix_mul_vec_eq, show even_embedding l = 2 * l from rfl, show scale_embedding l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem transpose_index_fst (d : ℕ) (n : prime_measure_index) : (flat_condition_transpose q d n).1 = n.1 := by
  unfold flat_condition_transpose
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem transpose_eq_self_of_not_mem_1 {d : ℕ} {n : prime_measure_index} (h : n ∉ both q (Finset.range d)) :
    flat_condition_transpose q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (mem_paired_span_iff.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem transpose_index_involutive (q d : ℕ) : Function.Involutive (flat_condition_transpose q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [flat_condition_transpose, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [flat_condition_transpose, h1, h2, hb, *]; rfl
    · simp [flat_condition_transpose, h2]; rfl
  · simp [flat_condition_transpose, h1]; rfl

theorem move_integral_tuple (hq : 2 ≤ q) (d : ℕ) : ∃ τ : residue_coordinate_space,
    (∀ g : finitary_linear_group (ZMod q), finitary_linear_group.GeneratedFunctionAlgebra g d → τ * lie_representation_of_adjoint_generation q even_embedding g = lie_representation_of_adjoint_generation q scale_embedding g * τ) ∧ ∀ l < d,
      (exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)}).move τ.1 = exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)} ∧
        (exists_common_exceptional_integer {sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)}).move τ.1 = exists_common_exceptional_integer {sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (flat_condition_transpose q d (k, m)).2) fun m => by
    change (flat_condition_transpose q d (k, (flat_condition_transpose q d (k, m)).2)).2 = m
    rw [show ((k, (flat_condition_transpose q d (k, m)).2) : prime_measure_index) = flat_condition_transpose q d (k, m) from Prod.ext
        (transpose_index_fst (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (transpose_index_involutive q d ((k, m) : prime_measure_index))
  have ht : permute_prime_index t = flat_condition_transpose q d := funext fun n => Prod.ext (transpose_index_fst (q := q) d n).symm rfl
  have inv : ∀ n, permute_prime_index t (permute_prime_index t n) = n := fun n => by rw [ht]; exact transpose_index_involutive q d n
  have hτ : Renaming (coordinatewise_perm t) (both q (Finset.range d)) :=
    FiniteMeasureModels.renaming_of_fixed_complement inv fun n hn => ht ▸ transpose_eq_self_of_not_mem_1 hn
  let τ : residue_coordinate_space := ⟨coordinatewise_perm t, _, hτ⟩
  have hc : ∀ m, prime_power_lift_condition_reindex τ (exists_geometric_bound_of_generators q m) = exists_geometric_bound_of_generators q (flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q m)).2 := fun m => rfl
  have block_matrix_complexity_bound : ∀ l < d, prime_power_lift_condition_reindex τ (exists_geometric_bound_of_generators q (even_embedding l)) = exists_geometric_bound_of_generators q (scale_embedding l) := fun l hl => by
    rw [hc, transpose_even_embedding hl]; rfl
  have h_mem_1919 : ∀ l < d, prime_power_lift_condition_reindex τ (exists_geometric_bound_of_generators q (scale_embedding l)) = exists_geometric_bound_of_generators q (even_embedding l) := fun l hl => by
    rw [hc, scale_embedding_eq_even_embedding hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := renaming_of_generated_algebra even_embedding hq hg
    have hO := renaming_of_generated_algebra scale_embedding hq hg
    have sub := prime_indices_sandwich (q := q) d
    refine eq_of_reindex_eq hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := mem_paired_span_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [reindex_mul] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [block_matrix_complexity_bound l hl', reindex_embedded_generator hq, reindex_embedded_generator hq,
        gram_form_apply_eq_sum fun m hm => block_matrix_complexity_bound m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [h_mem_1919 l hl', generator_bound_rename hE (factorial_exp_not_mem_even_indices d l), h_mem_1919 l hl',
        generator_bound_rename hO (even_embedding_not_mem_indices d l)]
  · ext a b
    simp only [coefficient_order_condition.move_iff_1, coefficient_order_condition.invariant_pair_approximation_iff, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : prime_measure_index}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show permute_prime_index t (sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) = sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) by rw [ht, transpose_even_embedding hl])
  · ext a b
    simp only [coefficient_order_condition.move_iff_1, coefficient_order_condition.uniform_criterion_iff_congruent, Finset.mem_singleton]
    have e : ∀ n, permute_prime_index t n = sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) ↔ n = sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show permute_prime_index t n = _ from h', ht, transpose_even_embedding hl]),
        fun h' => by rw [show n = _ from h', ht, scale_embedding_eq_even_embedding hl]⟩
    constructor
    · intro H n hn
      have := H (permute_prime_index t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : prime_measure_index}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show permute_prime_index t n = _ from h', ht, scale_embedding_eq_even_embedding hl]))

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
