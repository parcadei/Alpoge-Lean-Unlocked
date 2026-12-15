module

public import P.Core_M91773
public import P.BasePowMono_M19577
public import P.FormallyEtaleDerivationExtension_M15065

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102
namespace FiniteMatrix_5
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_pow_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨relation_to_origin_finite hS, (T.fin _ (transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι))).2⟩)
    (T.rel_triangle_1 _ _ _)

theorem scale_transform_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.exists_monic_annihilator_of_commute S φ ≤ T.exists_monic_annihilator_of_commute S' φ :=
  ENNReal.toReal_mono (rel_pow_ne_top hS' φ) (T.rel_monotone_left h _)

theorem submodule_dimension_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.exi_111 S ≤ T.exi_111 S' := scale_transform_mono hS' h 1

theorem invariant_iff_forall_mem (hS : T.PrincipalPartBasis S) : T.exists_nsmul_mem_lattice_span S = S :=
  le_antisymm (saturation_le_prime hS.1 hS le_rfl) (principal_part_basis_limit hS.1 hS.2.1).2.1

theorem map_le_pow_of_le_pow (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_monomial_1 t h).trans (map_pow_le_pow_1 t T.o)

theorem annihilator_bound_comparison (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.exists_monic_annihilator_of_commute S φ ≤ (T.rel S (T.exists_group_factorization φ S')).toReal + T.exists_monic_annihilator_of_commute S' φ := by
  have h := T.rel_triangle_1 S (T.exists_group_factorization φ S') (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))
  rw [exists_group_factorization, T.rel_sup_right_1] at h
  have fin : T.rel S (T.exists_group_factorization φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_pow_ne_top hS φ) (T.rel_antitone_right_1 S le_sup_right)
  rw [exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, ← ENNReal.toReal_add fin (rel_pow_ne_top hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, rel_pow_ne_top hS' φ⟩) h

theorem principal_part_basis_and_tendsto {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.PrincipalPartBasis (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.exists_monic_annihilator_of_commute (A x) φ) l (𝓝 (T.exists_monic_annihilator_of_commute S φ))) :
    T.PrincipalPartBasis S ∧ Tendsto (fun x => T.exi_111 (A x)) l (𝓝 (T.exi_111 S)) := by
  refine ⟨(nonneg_separator_eq_mul hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((nonneg_separator_eq_mul (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem tendsto_minor_rank {A : ℕ → T.Sub ι} (hA : ∀ n, T.PrincipalPartBasis (A n)) (mono : Monotone A) :
    ∃ S, T.PrincipalPartBasis S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.exi_111 (A n)) atTop (𝓝 (T.exi_111 S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := exists_range_limit (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) origin_mem_unit_cone_1 fun _ => (hA _).2.1
  set S := T.subspace_supremum (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ origin_mem_unit_cone_1 (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (principal_part_basis_and_tendsto hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.exists_group_factorization φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.exists_monic_annihilator_of_commute S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => scale_transform_mono hS (le' n) φ
  exact sub_le_iff_le_add'.2 (annihilator_bound_comparison hS (hA n).1 φ)

theorem tendsto_minor_rank_of_approximation {A : ℕ → T.Sub ι} (hA : ∀ n, T.PrincipalPartBasis (A n)) (anti : Antitone A) :
    ∃ S, T.PrincipalPartBasis S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.exi_111 (A n)) atTop (𝓝 (T.exi_111 S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := relative_measure_tendsto_zero (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.subspace_sup (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (principal_part_basis_and_tendsto hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.exists_group_factorization φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.exists_monic_annihilator_of_commute S φ))
    (fun n => scale_transform_mono (hA n).1 (le' n) φ) fun n => annihilator_bound_comparison (hA n).1 hS φ

variable (T ι) in
def matrix_index_type : Type := {S : T.Sub ι // T.PrincipalPartBasis S}

def matrix_index_of_subobject (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : matrix_index_type T ι := ⟨T.exists_nsmul_mem_lattice_span S, (principal_part_basis_limit hS ho).1⟩

instance : SemilatticeInf (matrix_index_type T ι) := Subtype.semilatticeInf fun _ _ => PrincipalPartBasis.log_quadratic_bound

theorem le_matrix_extension (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (matrix_index_of_subobject S hS ho).1 := (principal_part_basis_limit hS ho).2.1

instance : Lattice (matrix_index_type T ι) where
  sup X Y := matrix_index_of_subobject (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (le_matrix_extension _ _)
  le_sup_right _ _ := le_sup_right.trans (le_matrix_extension _ _)
  sup_le X Y Z h h' := saturation_le_prime ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (matrix_index_type T ι))

theorem model_invariant_add (X Y : matrix_index_type T ι) : T.exi_111 (X ⊔ Y).1 + T.exi_111 (X ⊓ Y).1 = T.exi_111 X.1 + T.exi_111 Y.1 := by
  have e := lattice_span_rank_add X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [invariant_iff_forall_mem X.2, invariant_iff_forall_mem Y.2, invariant_iff_forall_mem (X.2.log_quadratic_bound Y.2)] at e

theorem strict_mono_minor_rank : StrictMono fun X : matrix_index_type T ι => T.exi_111 X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.eq_of_le_of_coatom Y.2 h.le h'))

instance : Con_101 (matrix_index_type T ι) where
  val X := T.exi_111 X.1
  sym_101 := model_invariant_add
  strict := strict_mono_minor_rank
  up A h _ := (tendsto_minor_rank (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendsto_minor_rank_of_approximation (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def binary_polynomial_map (t : Matrix κ ι ℤ) (X : matrix_index_type T ι) : matrix_index_type T κ :=
  matrix_index_of_subobject (X.1.map t) (T.matrix_mem_1 t _ X.2.1) (map_le_pow_of_le_pow t X.2.2.1)

theorem monotone_matrix_polynomial_map (t : Matrix κ ι ℤ) : Monotone (binary_polynomial_map (T := T) t) := fun X Y h =>
  saturation_le_prime (T.matrix_mem_1 t _ X.2.1) (binary_polynomial_map t Y).2 ((map_monomial_1 t h).trans (le_matrix_extension _ _))

theorem dimension_map_add_kernel (hS : T.PrincipalPartBasis S) (t : Matrix κ ι ℤ) :
    T.exi_111 S = T.exi_111 (T.exists_nsmul_mem_lattice_span (S.map t)) + T.exi_111 (S ⊓ exi_108 t ⊥) := by
  have e := lattice_span_inf t hS.1 hS.2.1
  rwa [invariant_iff_forall_mem hS, invariant_iff_forall_mem (hS.subspace_correspondence_inf_matrix t bot_basis_and_rank.1)] at e

theorem controlled_product_binary_polynomial_map_le (t : Matrix κ ι ℤ) (X Y : matrix_index_type T ι) : Con_101.is_term_conditional_prod (binary_polynomial_map t X) (binary_polynomial_map t Y) ≤ Con_101.is_term_conditional_prod X Y := by
  refine Con_101.controlled_product_with_indicator_map_le (monotone_matrix_polynomial_map t) (fun X Y h => ?_) X Y
  have h' : T.exi_111 (Y.1 ⊓ exi_108 t ⊥) ≤ T.exi_111 (X.1 ⊓ exi_108 t ⊥) :=
    submodule_dimension_mono (X.2.subspace_correspondence_inf_matrix t bot_basis_and_rank.1).1 (inf_le_inf_right _ h)
  change T.exi_111 (T.exists_nsmul_mem_lattice_span (X.1.map t)) - T.exi_111 (T.exists_nsmul_mem_lattice_span (Y.1.map t)) ≤ T.exi_111 X.1 - T.exi_111 Y.1
  linarith [dimension_map_add_kernel X.2 t, dimension_map_add_kernel Y.2 t]

end FiniteMatrix_5
end Ari_102
