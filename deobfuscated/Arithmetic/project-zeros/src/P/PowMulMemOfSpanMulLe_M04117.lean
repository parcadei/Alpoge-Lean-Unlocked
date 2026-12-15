module
public import P.AffineRelationSystem_M23717
public import P.ExistsSimultaneousValuationWitness_M33960
public import P.BilinearAddSmulRight_M26203

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis

theorem Cone.box_cone_generated {L : Type} [CompleteValuedLattice L] (gen : Set (Mri_100 L)) : BoxCone {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.pow_mul_mem_of_span_mul_le {L : Type} [CompleteValuedLattice L] {gen 𝒦 : Set (Mri_100 L)} (h : BoxCone 𝒦) (sub : gen ⊆ 𝒦)
    {y : Mri_100 L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : fib_100 p m} {d : ℕ}

def AuxiliarySizeBounds (g : fib_100 p m) (d : ℕ) : Prop :=
  nonproportional_of_distinct_unit_residues g d = nonproportional_of_distinct_unit_residues 1 d ∧ (exists_rational_shift_diagonal g fun _ : Fin d => m + 1) = low p m d

theorem eventually_auxiliary_size_bounds (g : fib_100 p m) : ∀ᶠ d in atTop, AuxiliarySizeBounds g d :=
  (diagonal_eq_low g).mono fun _ h => h.2

theorem AuxiliarySizeBounds.gluing_degree_le_low (lie_representation_subquotient : AuxiliarySizeBounds g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j ≤ low p m d := by
  rw [← lie_representation_subquotient.2]
  exact (base_change_mono _ hj).trans (le_iSup (fun k : Fin d => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem AuxiliarySizeBounds.lie_equations_mem_of_le (lie_representation_subquotient : AuxiliarySizeBounds g d) {l : ℕ} (hl : d ≤ l) : lie_preservation_equations l ∈ nonproportional_of_distinct_unit_residues g d := by
  rw [lie_representation_subquotient.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace DerivationEmbeddingInvariance

def exists_nonsingular_derivative_matrix (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : fib_100 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l))} x}

def filtered_piece_le_homogeneous_image (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fib_100 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.exists_nonsingular_derivative_matrix γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.prime_model_element γ lam ι m d}

variable [W.IsDense] (ok : AffineRelationSystem p γ lam)
include ok

theorem rational_shift_diagonal_mem {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.irreducibility_scalar γ ι (exists_rational_shift_diagonal g j) ∈ S.exists_nonsingular_derivative_matrix γ ι g d := by
  rw [S.eval_rational_shift ok.pf hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  exact (Cone.box_cone_generated _).prime_power_fiber_scaling_finset_sum fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem derivative_matrix_additive_cone : AdditivePairingCone (S.exists_nonsingular_derivative_matrix γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.exists_additive_pairing_cone_2 (n := m + 1) (E := fun l : Fin d => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) (uniformization_of_basis_images g d)
  have le : S.exists_nonsingular_derivative_matrix γ ι g d ⊆ ℒ := fun x => Cone.pow_mul_mem_of_span_mul_le ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem related_images_of_derivative_mem {z : W.M.F} (hz : z ∈ S.exists_nonsingular_derivative_matrix γ ι g d) : RelatedMatrixImages z := by
  obtain ⟨a, rfl⟩ :=
    S.exists_valuation_representation (E := fun l : Fin d => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) ok.pf (uniformization_of_basis_images g d) hz
  exact S.related_matrix_images_of_witness ok.pf (uniformization_of_basis_images g d) a

theorem weighted_matrix_prime_model (lie_representation_subquotient : AuxiliarySizeBounds g d) {z : W.M.F} (hz : z ∈ S.exists_nonsingular_derivative_matrix γ ι g d) :
    Mri_100.weighted_witt_matrix_condition (S.irreducibility_scalar γ ι (low p m d)) (S.prime_model_element γ lam ι m d) z := by
  have o := (S.low_degree_compatible_and_mem_polar (ι := ι) ok m d).1
  refine o.weighted_condition_iff_elimination.2 (Cone.pow_mul_mem_of_span_mul_le (𝒦 := {z | MetricCone.HomogeneousEliminationData _ _ z})
    ⟨by simp [MetricCone.HomogeneousEliminationData], fun c _ h => h.smul c, fun _ h _ h' => HomogeneousEliminationData.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.gluing_component_eq_comparison ok.pf (local_fraction_spec g l) hj]
  exact o.weighted_condition_iff_elimination.1 (S.low_submodule_compatibility ok (lie_representation_subquotient.gluing_degree_le_low l hj))

theorem filtered_piece_additive_cone (lie_representation_subquotient : AuxiliarySizeBounds g d) : AdditivePairingCone (S.filtered_piece_le_homogeneous_image γ lam ι g d) := by
  have adj_100 := (S.low_degree_compatible_and_mem_polar (ι := ι) ok m d).1
  exact (S.derivative_matrix_additive_cone ok).shift adj_100.symm fun x hx =>
    (add_comm _ _).trans (adj_100.weighted_condition_iff_elimination.1 (S.weighted_matrix_prime_model ok lie_representation_subquotient hx))

theorem related_images_of_filtered_mem (lie_representation_subquotient : AuxiliarySizeBounds g d) {y : W.M.F} (hy : y ∈ S.filtered_piece_le_homogeneous_image γ lam ι g d) : RelatedMatrixImages y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.irreducibility_scalar γ ι (low p m d) ∈ S.exists_nonsingular_derivative_matrix γ ι g d := lie_representation_subquotient.2 ▸ S.rational_shift_diagonal_mem ok fun _ => le_rfl
  refine related_images_add_smul (S.low_degree_compatible_and_mem_polar ok m d).1 (S.weighted_matrix_prime_model ok lie_representation_subquotient hz) (fun a a' => ?_) b
  exact S.related_images_of_derivative_mem ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem eventually_witt_lift_mem {N : WeightedIrreducibilityBounds p m} (h : MatrixSplittingConditions g N) :
    ∀ᶠ d in atTop, S.blo_106 γ lam ι N ∈ S.filtered_piece_le_homogeneous_image γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.submodule_constructions_eq_of_fg (shift_diagonal_fg g j), shift_diagonal_extend hd]
    exact ⟨_, S.rational_shift_diagonal_mem ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [eventually_auxiliary_size_bounds g, eventually_ge_atTop d₀] with d lie_representation_subquotient hd
    rw [diagonal_sup_extend hd, S.decompose_at_filtration_cut ok fun l hl => le_sup_right (a := exists_rational_shift_diagonal g _) (lie_representation_subquotient.lie_equations_mem_of_le hl),
      ← lie_representation_subquotient.2, diagonal_inf_eq_self (hj' le_rfl)]
    exact ⟨_, S.rational_shift_diagonal_mem ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem eventually_mem_filtered_image {y : W.M.F} (h : Cone (S.blo_106 γ lam ι '' {N | MatrixSplittingConditions g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.filtered_piece_le_homogeneous_image γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_witt_lift_mem ok hN
  | zero => exact (eventually_auxiliary_size_bounds g).mono fun d lie_representation_subquotient => (S.filtered_piece_additive_cone ok lie_representation_subquotient).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', eventually_auxiliary_size_bounds g] with d a b lie_representation_subquotient
    exact (S.filtered_piece_additive_cone ok lie_representation_subquotient).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, eventually_auxiliary_size_bounds g] with d a lie_representation_subquotient
    exact (S.filtered_piece_additive_cone ok lie_representation_subquotient).smul c _ a

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
