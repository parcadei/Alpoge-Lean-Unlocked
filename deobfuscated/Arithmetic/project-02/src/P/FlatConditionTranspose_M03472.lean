module

public import P.ExistsFractionOfAdjoinEq_M60767
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
variable {q : ℕ} {Γ Δ : Type}

theorem reindex_mul (g g' : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * g') Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g' Z) := rfl

theorem factorial_exp_bound_inj {a b : ℕ} : sum_sq_norm_inner_matrix_mul_vec_eq q a = sum_sq_norm_inner_matrix_mul_vec_eq q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem even_embedding_ne_scale_embedding (a b : ℕ) : even_embedding a ≠ scale_embedding b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem mem_index_set_iff {ι : ℕ ↪ ℕ} {d : ℕ} {n : prime_measure_index} : n ∈ prime_measure_indices q ι d ↔ ∃ l < d, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) = n := by
  simp [prime_measure_indices]
theorem factorial_exp_not_mem_even_indices (d l : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) ∉ prime_measure_indices q even_embedding d := fun h =>
  let ⟨m, _, e⟩ := mem_index_set_iff.1 h
  even_embedding_ne_scale_embedding m l (factorial_exp_bound_inj.1 e)
theorem disjoint_of_disjoint_embedding_ranges {ι : ℕ ↪ ℕ} {I : Finset prime_measure_index} (h : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ∉ I) (d : ℕ) : Disjoint I (prime_measure_indices q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := mem_index_set_iff.1 hn; e ▸ h l
theorem disjoint_prime_measure_indices (d d' : ℕ) : Disjoint (prime_measure_indices q even_embedding d) (prime_measure_indices q scale_embedding d') := disjoint_of_disjoint_embedding_ranges (factorial_exp_not_mem_even_indices d) d'

theorem depends_on_local_coordinates {I : Finset prime_measure_index} {l : ℕ} (h : sum_sq_norm_inner_matrix_mul_vec_eq q l ∈ I) : DependsOn (exists_geometric_bound_of_generators q l) (I : Set prime_measure_index) :=
  fun _ _ e => by rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, e _ h]

theorem eq_of_reindex_eq (hq : 2 ≤ q) {g g' : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, sum_sq_norm_inner_matrix_mul_vec_eq q l = n ∧ prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = prime_power_lift_condition_reindex g' (exists_geometric_bound_of_generators q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have sta_101 : Setoid.ker (exists_geometric_bound_of_generators q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [factorial_exp_bound_spec hq l] at sta_101
    exact coefficient_order_condition.invariant_pair_approximation_iff.1 sta_101 _ (Finset.mem_singleton_self _)
  · exact (coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg.exi_104.1 ω) n hn).trans (coefficient_order_condition.uniform_criterion_iff_congruent.1 (hg'.exi_104.1 ω) n hn).symm

theorem gram_form_apply_eq_sum {ι : ℕ ↪ ℕ} {g : residue_coordinate_space} {a : ℕ →₀ ZMod q} {f : ℕ → characteristic_locus → ZMod q}
    (h : ∀ l ∈ a.support, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q (ι l)) = f l) :
    prime_power_lift_condition_reindex g (gram_form_eq_quadratic_of_sum q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem finite_group_coordinate_comparison [Fintype Γ] [Fintype Δ] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 A B)) : siegel_uniformization_1 (exi_114 B A) :=
  let ⟨hA, hB, hi⟩ := uniform_pair_iff.1 h
  uniform_pair_iff.2 ⟨hB, hA, hi.symm⟩
theorem siegel_uniformization_unit_shear [Fintype Γ] [AddCommGroup Γ] {A B : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 A B)) :
    siegel_uniformization_1 (exi_114 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := uniform_pair_iff.1 h
  let ⟨hA', hi'⟩ := hi.finite_polynomial_system_estimate hA Equiv.addRight
  uniform_pair_iff.2 ⟨hA', hB, hi'⟩
theorem uniformizations_equivalent [Fintype Γ] {A B : characteristic_locus → Γ} (hA : siegel_uniformization_1 A) (hB : siegel_uniformization_1 B) : residue_families_compatible A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset prime_measure_index := (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) ∪ s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)
theorem mem_paired_span_iff {s : Finset ℕ} {n : prime_measure_index} : n ∈ both q s ↔ ∃ l ∈ s, sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) = n ∨ sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem generator_bound_rename {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) {l : ℕ} (h : sum_sq_norm_inner_matrix_mul_vec_eq q l ∉ I) :
    prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q l) = exists_geometric_bound_of_generators q l :=
  Renaming.reindex_eq_self_of_depends_on hg (Finset.disjoint_singleton_right.2 h) (depends_on_local_coordinates (Finset.mem_singleton_self _))

def is_admissible_residue_configuration (q : ℕ) (s : Finset ℕ) (σ : residue_coordinate_space) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators q (even_embedding l)) = (fun ω => exists_geometric_bound_of_generators q (even_embedding l) ω + exists_geometric_bound_of_generators q (scale_embedding l) ω) ∧ prime_power_lift_condition_reindex σ (exists_geometric_bound_of_generators q (scale_embedding l)) = exists_geometric_bound_of_generators q (scale_embedding l)
theorem admissible_residue_configuration_iff {p j d : ℕ} {σ : residue_coordinate_space} : WeightedTriangularSubstitution p j d σ ↔ is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [WeightedTriangularSubstitution, is_admissible_residue_configuration, Finset.mem_range]
  rfl

theorem scaled_embedding_family_bound [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    siegel_uniformization_1 (exi_114 (fun ω (l : s) => exists_geometric_bound_of_generators q (even_embedding l) ω) fun ω (l : s) => exists_geometric_bound_of_generators q (scale_embedding l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => exists_geometric_bound_of_generators q (ι l) ω)
      ((s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) : Finset prime_measure_index) : Set prime_measure_index) := fun ι _ _ e =>
    funext fun l => depends_on_local_coordinates (Finset.mem_image_of_mem (fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) l.2) e
  refine uniform_pair_iff.2 ⟨uniformization_row_sum hq ((Function.Embedding.subtype _).trans even_embedding),
    uniformization_row_sum hq ((Function.Embedding.subtype _).trans scale_embedding), indep_of_disjoint_supports (dep even_embedding) (dep scale_embedding) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact even_embedding_ne_scale_embedding a b (factorial_exp_bound_inj.1 e).symm

theorem exists_admissible_residue_config [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, is_admissible_residue_configuration q s σ := by
  have E : ∀ l : s, DependsOn (exists_geometric_bound_of_generators q (even_embedding l)) (both q s : Set prime_measure_index) := fun l =>
    depends_on_local_coordinates (mem_paired_span_iff.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (exists_geometric_bound_of_generators q (scale_embedding l)) (both q s : Set prime_measure_index) := fun l =>
    depends_on_local_coordinates (mem_paired_span_iff.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (uniformizations_equivalent (scaled_embedding_family_bound hq s) (siegel_uniformization_unit_shear (scaled_embedding_family_bound hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace is_admissible_residue_configuration
variable {s t : Finset ℕ} {σ σ' : residue_coordinate_space}

theorem gram_form_decomposition (h : is_admissible_residue_configuration q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum q even_embedding a) = fun ω => gram_form_eq_quadratic_of_sum q even_embedding a ω + gram_form_eq_quadratic_of_sum q scale_embedding a ω := by
  rw [gram_form_apply_eq_sum fun l hl => (h.2 l (ha hl)).1]
  simp only [gram_form_eq_quadratic_of_sum, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem scale_gram_form_invariant (h : is_admissible_residue_configuration q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : prime_power_lift_condition_reindex σ (gram_form_eq_quadratic_of_sum q scale_embedding a) = gram_form_eq_quadratic_of_sum q scale_embedding a :=
  gram_form_apply_eq_sum fun l hl => (h.2 l (ha hl)).2
end is_admissible_residue_configuration

theorem reindex_embedded_generator (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : finitary_linear_group (ZMod q)) (l : ℕ) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q ι g) (exists_geometric_bound_of_generators q (ι l)) = gram_form_eq_quadratic_of_sum q ι (g.1 (Finsupp.single l 1)) := by
  rw [← gram_single_eq, residue_coordinate_equivariance ι hq]

theorem is_admissible_residue_configuration.commute_local_parameter_pow (hq : 2 ≤ q) {d : ℕ} {σ : residue_coordinate_space} (h : is_admissible_residue_configuration q (Finset.range d) σ) {g : finitary_linear_group (ZMod q)}
    (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : σ * (lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g) = lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g * σ := by
  have coordinate_matrix_linear_map_2 := renaming_of_generated_algebra even_embedding hq hg
  have h_loc_9793 := renaming_of_generated_algebra scale_embedding hq hg
  have r : Renaming (lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g).1 (both q (Finset.range d)) :=
    (coordinate_matrix_linear_map_2.mono Finset.subset_union_left).mul (h_loc_9793.mono Finset.subset_union_right)
  have h_lt_1320 : ∀ l < d, prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g) (exists_geometric_bound_of_generators q (even_embedding l)) = gram_form_eq_quadratic_of_sum q even_embedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [reindex_mul, Renaming.reindex_eq_self_of_depends_on h_loc_9793 (disjoint_prime_measure_indices d d).symm (depends_on_local_coordinates (mem_index_set_iff.2 ⟨l, hl, rfl⟩)),
        reindex_embedded_generator hq]
  have h_lt_1007 : ∀ l < d, prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q even_embedding g * lie_representation_of_adjoint_generation q scale_embedding g) (exists_geometric_bound_of_generators q (scale_embedding l)) = gram_form_eq_quadratic_of_sum q scale_embedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [reindex_mul, reindex_embedded_generator hq, Renaming.reindex_eq_self_of_depends_on coordinate_matrix_linear_map_2 (disjoint_prime_measure_indices d d) (depends_on_of_support_subset_range scale_embedding (hg.2 l hl))]
  refine eq_of_reindex_eq hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := mem_paired_span_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [reindex_mul, h_lt_1320 l hl', h.gram_form_decomposition (hg.2 l hl'), reindex_mul _ σ, (h.2 l hl).1, ← h_lt_1320 l hl', ← h_lt_1007 l hl']
    rfl
  · rw [reindex_mul, h_lt_1007 l hl', h.scale_gram_form_invariant (hg.2 l hl'), reindex_mul _ σ, (h.2 l hl).2, h_lt_1007 l hl']

def flat_condition_transpose (q d : ℕ) (n : prime_measure_index) : prime_measure_index :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem transpose_even_embedding {d l : ℕ} (h : l < d) : flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)) = sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem scale_embedding_eq_even_embedding {d l : ℕ} (h : l < d) : flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)) = sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem transpose_index_fst (d : ℕ) (n : prime_measure_index) : (flat_condition_transpose q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show flat_condition_transpose q d n = _ from ite_eq_left h]
  · rw [show flat_condition_transpose q d n = _ from ite_eq_right h]
theorem transpose_eq_self_of_not_mem_1 {d : ℕ} {n : prime_measure_index} (h : n ∉ both q (Finset.range d)) : flat_condition_transpose q d n = n := by
  refine ite_eq_right fun hn => h (mem_paired_span_iff.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem transpose_index_involutive (q d : ℕ) : Function.Involutive (flat_condition_transpose q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := mem_paired_span_iff.1 hn <;> rw [Finset.mem_range] at hl
    · rw [transpose_even_embedding hl, scale_embedding_eq_even_embedding hl]
    · rw [scale_embedding_eq_even_embedding hl, transpose_even_embedding hl]
  · rw [transpose_eq_self_of_not_mem_1 hn, transpose_eq_self_of_not_mem_1 hn]

theorem move_integral_tuple (hq : 2 ≤ q) (d : ℕ) : ∃ τ : residue_coordinate_space,
    (∀ g : finitary_linear_group (ZMod q), finitary_linear_group.GeneratedFunctionAlgebra g d → τ * lie_representation_of_adjoint_generation q even_embedding g = lie_representation_of_adjoint_generation q scale_embedding g * τ) ∧ ∀ l < d,
      (exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)}).move τ.1 = exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)} ∧ (exists_common_exceptional_integer {sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)}).move τ.1 = exists_common_exceptional_integer {sum_sq_norm_inner_matrix_mul_vec_eq q (scale_embedding l)} := by
  obtain ⟨t, ht, thr_101, move⟩ := move_eq_image_of_perm (transpose_index_involutive q d).toPerm
    (fun n => congrArg (· + 2) (transpose_index_fst d n)) _ fun _ => transpose_eq_self_of_not_mem_1
  let τ : residue_coordinate_space := ⟨t, _, ht⟩
  have co : ∀ {a b}, flat_condition_transpose q d (sum_sq_norm_inner_matrix_mul_vec_eq q a) = sum_sq_norm_inner_matrix_mul_vec_eq q b → prime_power_lift_condition_reindex τ (exists_geometric_bound_of_generators q a) = exists_geometric_bound_of_generators q b := fun {a b} e => funext fun ω => by
    have := thr_101 (t.symm ω) (sum_sq_norm_inner_matrix_mul_vec_eq q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have coordinate_matrix_linear_map_2 := renaming_of_generated_algebra even_embedding hq hg
    have h_loc_9793 := renaming_of_generated_algebra scale_embedding hq hg
    refine eq_of_reindex_eq hq (ht.mul (coordinate_matrix_linear_map_2.mono Finset.subset_union_left)) ((h_loc_9793.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := mem_paired_span_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [reindex_mul, reindex_mul, co (transpose_even_embedding hl), reindex_embedded_generator hq, reindex_embedded_generator hq]
      exact gram_form_apply_eq_sum fun m hm => co (transpose_even_embedding (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [reindex_mul, reindex_mul, generator_bound_rename coordinate_matrix_linear_map_2 (factorial_exp_not_mem_even_indices d l), co (scale_embedding_eq_even_embedding hl),
        Renaming.reindex_eq_self_of_depends_on h_loc_9793 (disjoint_prime_measure_indices d d).symm (depends_on_local_coordinates (mem_index_set_iff.2 ⟨l, hl, rfl⟩))]
  · have := move {sum_sq_norm_inner_matrix_mul_vec_eq q (even_embedding l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, transpose_even_embedding hl] at this

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
