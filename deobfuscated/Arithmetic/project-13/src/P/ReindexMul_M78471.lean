import P.LiftedBasisScaleColumn_M14970
import P.SubmodulePreorder_M60356
import P.MatrixBoundsOfEntrywiseApprox_M33362

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace block_witt_lift_support_condition
open PrimeLocalAnalysis PrimeMass_5 PrimeMeasureTheory_1

variable {p m : ℕ}

theorem hyp_inf_low_succ (l : ℕ) : (hyp (1 : fib_100 p m) l ⊓ low p m (l + 1) : WeightedIrreducibilityBounds p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, FinitelySupportedSubmodules.mem_hyp_one_iff, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem lie_equation_mem_hyperplane {l k : ℕ} (hk : l + 1 ≤ k) : (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ hyp (1 : fib_100 p m) l := by
  rw [FinitelySupportedSubmodules.mem_hyp_one_iff]
  simp [Finsupp.single_apply]
  omega

end block_witt_lift_support_condition

open PrimeLocalAnalysis PrimeMass_5 PrimeMeasureTheory_1 block_witt_lift_support_condition in
theorem prime_congruence : block_witt_lift_support_condition := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)
  set I₀ := prime_measure_indices (p ^ (m + 1)) ι l
  set B := prime_power_fiber_scaling_finset_sum (Finset.range l) fun k => S.co (recursive_weight_bound U) lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))
  have h_loc_16298 := rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization (ι := ι) (m := m) l) lam
  have h_loc_19461 : DependsOn E ({signed_matrix_term p m ι l} : Finset prime_measure_index) :=
      depends_on_of_index_mem (Finset.mem_singleton_self _)
  have add_le_of_power_bounds := bounded_partial_sums (fun k => rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization (ι := ι) (m := m) k) lam) l
  have h_loc_2979 := bounded_coordinate_projection (ι := ι) S ok.pf (le_refl (low p m l))
  have union : prime_measure_indices (p ^ (m + 1)) ι (l + 1) = {signed_matrix_term p m ι l} ∪ I₀ := by
    rw [prime_measure_indices_succ, Finset.union_comm]
    simp [embedded_prime_indices]
    rfl
  have disjoint_span_image_1 : Disjoint ({signed_matrix_term p m ι l} : Finset prime_measure_index) I₀ := by
    simpa [embedded_prime_indices] using (disjoint_prime_embedded_indices (ι := ι) (p ^ (m + 1)) l).symm
  have h_loc_20136 : I₀ ⊆ prime_measure_indices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_loc_18455 := (h_loc_2979.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono h_loc_20136
  have h_loc_16584 := (add_le_of_power_bounds.2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono h_loc_20136
  have h_loc_17459 := (bounded_projection_parameter (Nat.lt_succ_self l) h_loc_16298.2).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)
  have h_loc_6510 := (bounded_parameter_set_of_loc (W := W) ⟨_, finite_coordinate_projection_depends_on I₀⟩).supported_on_of_depends_on (finite_coordinate_projection_depends_on I₀) |>.mono h_loc_20136
  have swap := (polar_cone_of_indep (independent_coordinate_projection (ι := ι) (m := m) l) zero_mem_polar_cone h_loc_16298.1
      (by rw [zero_box_add_1]; exact h_loc_16298.1)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.zero) h_loc_16298.2 h_loc_2979 add_le_of_power_bounds.2).2.2
  rw [zero_box_add_1, zero_box_add_1] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l) =
      S.co (recursive_weight_bound U) lam (m + 1) E ⊞₂ lam • finite_coordinate_element W {signed_matrix_term p m ι l} := by
    rw [S.decompose_at_filtration_cut ok (d := l + 1) fun k hk => lie_equation_mem_hyperplane hk, hyp_inf_low_succ, DerivationEmbeddingInvariance.prime_model_element,
      S.sum_eq_term_add_erase ok (Nat.lt_succ_self l), range,
      coordinate_smul_add_assoc h_loc_18455 ((supported_box_cone_and_closed _).1.box _ h_loc_17459 _ h_loc_16584), swap, evaluation_matrix_condition_of_weight_le S ok.pf ok.le l,
      ← coordinate_smul_add_assoc h_loc_17459 ((supported_box_cone_and_closed _).1.smul lam _ h_loc_6510), ← smul_metric_cone_box, finite_coordinate_union_eq disjoint_span_image_1, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (supported_box_cone_and_closed _).1.box _ (h_loc_16298.2.supported_on_of_depends_on h_loc_19461) _
      ((supported_box_cone_and_closed _).1.smul lam _ (FiniteWeights_1.supported_on_finite_coordinates _))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

structure MeasuredPrimeFamily (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : Fin_101.{0} (padic_matrix_set_transform p)
  X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))
  φ : Ω.toint_102.Hom W.M.toint_102
  hφ : Fin_101.is_measure_preserving φ
  val : ∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) N
  Λ : CongruenceLineFamily X

def split_two_indices (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def witt_family_invariant {A : Type} [Fintype A] (r : A → witt_vector_ring p) : prime_residue_space_3 p :=
  ∑ k, Finsupp.single (split_two_indices A k) (r k)

open Classical in
def equivariant_action_of_compatibility {A : Type} [Fintype A] (m : ℕ) (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) : configuration_permutation_subgroup :=
  if h : ∃ g : configuration_permutation_subgroup, ∀ k, prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      Z k then h.choose else 1

def theta_residue_matrix {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) :
    local_measure_index W (m + 1) :=
  fun {_ _} _ _ Z w a => equivariant_action_of_compatibility m Z • PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
      PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def measured_prime_family_of_congruence_lines : Prop := (equivariant_prime_family_principle fun X => Nonempty (CongruenceLineFamily X)) →
  even_theta_bound_1 fun S U lam m => Nonempty (MeasuredPrimeFamily S U lam m)

def prime_power_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → characteristic_locus → ZMod (p ^ (m + 1))), siegel_uniformization_1 (fun ω α => Z α ω) →
    ∀ k, prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = Z k

def prime_residue_condition_6 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : MeasuredPrimeFamily S U lam m) (h h' : configuration_permutation_subgroup) (g : fib_100 p m) (v : prime_residue_space_3 p) (j : ℕ), v 0 = 0 →
      v.admissible_residue → j ≤ m + 1 →
    g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → prime_power_lift_condition_reindex h' (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations l)))) →
    h' • induced_element_map R.hφ (R.Λ.line v j) = h • induced_element_map R.hφ (R.Λ.line (fiber_action g v) j)

def modular_residue_condition_1 : Prop := residue_subgroup_condition → prime_residue_condition_6

def lie_equation_linear_combination : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → characteristic_locus → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : fib_100 p m, g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 ∧ aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (lie_preservation_equations (split_two_indices A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (lie_preservation_equations (split_two_indices A' β) : weighted_polynomial_submodule_of_lattice_pairs p m)

def modular_prime_condition : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) →
    (∀ k, norm_kronecker_eq_mul (fun j => a (α, j)) (k + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) k) →
    S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) E a

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def modular_matrix_condition_23 : Prop := prime_power_condition_4 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R :
    MeasuredPrimeFamily S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ (m + 1))) a,
      siegel_uniformization_1 (fun ω α => E α ω) →
    theta_residue_matrix R E 1 a = S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) E a

def modular_matrix_bound_2 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (witt_vector_ring p)) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    (∀ α l, (p : witt_vector_ring p) ^ (m + 1) ∣ w α l - w' α l) → theta_residue_matrix R Z w a = theta_residue_matrix R Z w' a

def residue_matrix_condition_1 : Prop := prime_power_condition_4 → prime_residue_condition_6 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R :
    MeasuredPrimeFamily S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (witt_vector_ring p)) a
    (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → g • theta_residue_matrix R Z w a =
        theta_residue_matrix R (fun α => prime_power_lift_condition_reindex g (Z α)) w a

def residue_matrix_property_3 : Prop := prime_power_condition_4 → prime_residue_condition_6 → lie_equation_linear_combination →
    even_theta_bound_1 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : MeasuredPrimeFamily S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → characteristic_locus → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_ring p)) a,
        siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IntegralDifferentialBasis w →
    theta_residue_matrix R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      theta_residue_matrix R Z (w * L.map (Int.cast : ℤ → witt_vector_ring p)) a

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def signed_level_realization {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup)
    (g : fib_100 p m) (a : ℕ) :
    Sig_100 W.M :=
  Sig_100.map (R.hφ.comp (W.ratio_multiplier_eq h)) (Sig_100.map (R.X.act.action_measure_preserving g) (R.X.padic_value_prime_zpow a))

def signed_level_prime_congruence_condition_1 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) (h : configuration_permutation_subgroup) (g : fib_100 p m)
      (l : A),
    siegel_uniformization_1 (fun ω α => Z α ω) → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ k, prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) = Z k) →
    ∀ a, (signed_level_realization R h g (split_two_indices A l)).weighted_witt_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) Z a)

def signed_level_prime_residue_bound : Prop := prime_power_condition_4 → prime_residue_condition_6 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R :
    MeasuredPrimeFamily S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) (h : configuration_permutation_subgroup) (g : fib_100 p m)
      (l : A),
    siegel_uniformization_1 (fun ω α => Z α ω) → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ k, prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_ring p)) a (t : (padic_matrix_set_transform p)ˣ), IntegralDifferentialBasis w →
      filtration_converges_at_prime p (fun D => unit_action_hom ((signed_level_realization R h g (split_two_indices A l)).tor p D (transform_padic_unit D t)) • theta_residue_matrix
          R Z w a)
        (theta_residue_matrix R Z (scale_witt_column l t w) a)

def prime_congruence_bound : Prop := prime_power_condition_4 → prime_residue_condition_6 → signed_level_prime_congruence_condition_1 → signed_level_prime_residue_bound → block_witt_lift_support_condition → prime_power_residue_action_compatibility →
  even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → characteristic_locus → ZMod (p ^ (m + 1))),
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → ∃ V : B → characteristic_locus → ZMod (p ^ (m + 1)),
      siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) ∧ siegel_uniformization_1 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Z V) (.inr b) N ∧
        level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Z' V) (.inr b) N

def signed_level_prime_congruence_condition : Prop := prime_power_condition_4 → prime_residue_condition_6 → signed_level_prime_congruence_condition_1 → signed_level_prime_residue_bound → block_witt_lift_support_condition →
    prime_power_residue_action_compatibility →
  even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R)
        (Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
            (exists_valuation_comparison_family ι (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m))) l N ∧
      N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) ∧
      N.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) (i l))

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

theorem prime_polynomial_system_estimate (data : measured_prime_family_of_congruence_lines) (h_arg_5168 : prime_power_condition_4) (move : modular_residue_condition_1)
    (base : modular_matrix_condition_23)
    (congr : modular_matrix_bound_2) (modular_action_equivariance : residue_matrix_condition_1) (names : lie_equation_linear_combination) (pull : residue_matrix_property_3) (the_104 : signed_level_prime_congruence_condition_1)
    (h_arg_7339 : signed_level_prime_residue_bound) (scaled_box_comparison : prime_congruence_bound) (finite_polynomial_system_estimate : modular_prime_condition) (second : signed_level_prime_congruence_condition)
    (h_arg_9450 : block_witt_lift_support_condition)
    (field_tower_polynomial_criterion : prime_power_residue_action_compatibility) : local_index_witness_of_congruence_lines := by
  intro _ exists_polynomial_lift_with_support lines p _ _ W _ D S U lam m hU hI ok
  have h_mem_2556 : prime_residue_condition_6 := move exists_polynomial_lift_with_support
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨theta_residue_matrix R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_arg_5168 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a int_109 h_mem_505 hw
    exact pull h_arg_5168 h_mem_2556 names p W D S U lam m hU hI ok R Z L w a int_109 h_mem_505 hw
  · intro A σ _ _ _ Z w a g int_109 hw
    exact modular_action_equivariance h_arg_5168 h_mem_2556 p W D S U lam m hU hI ok R Z w a g int_109 hw
  · intro A σ _ _ _ Z w w' a int_109 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a int_109 hw hc
  · intro A _ _ Z l int_109
    have e0 : (1 : fib_100 p m).1 (lie_preservation_equations 0) = lie_preservation_equations 0 := rfl
    have e1 : aeval_preserves_congruence (1 : fib_100 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ)
        ((1 : fib_100 p m).1 (lie_preservation_equations (split_two_indices A k)))) = Z k :=
      h_arg_5168 p m Z int_109
    exact ⟨_, the_104 p W D S U lam m hU hI ok R Z _ 1 l int_109 e0 e1 spec,
      h_arg_7339 h_arg_5168 h_mem_2556 p W D S U lam m hU hI ok R Z _ 1 l int_109 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' int_109 hZ'
    exact scaled_box_comparison h_arg_5168 h_mem_2556 the_104 h_arg_7339 h_arg_9450 field_tower_polynomial_criterion p W D S U lam m hU hI ok R Z Z' int_109 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact finite_polynomial_system_estimate p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_arg_5168 h_mem_2556 the_104 h_arg_7339 h_arg_9450 field_tower_polynomial_criterion p W D S U lam m hU hI ok R ι i l c hc

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.Pri_101

theorem prime_modular_system_property : measured_prime_family_of_congruence_lines := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.indexed_lift_measure_bound hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.meromorphic_data; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace modular_residue_condition_1

theorem reindex_mul {Γ : Type} (a b : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (a * b) Z = prime_power_lift_condition_reindex a (prime_power_lift_condition_reindex b Z) := by
  rfl

theorem reindex_inv_reindex_1 {Γ : Type} (a : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex a⁻¹ (prime_power_lift_condition_reindex a Z) = Z := by
  rw [← reindex_mul, inv_mul_cancel]
  rfl

end modular_residue_condition_1

open modular_residue_condition_1 in
theorem modular_residue_property_1 : modular_residue_condition_1 := by
  intro h_loc_16342 p _ _ W _ D S U lam m hU hUI h_loc_2816 R h h' g v j height_cons_one_le_sum hvu hj hg0 hgh h_loc_25116
  have key := h_loc_16342 prime_residue_condition_valid p W D S U lam m hU hUI h_loc_2816
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val height_cons_one_le_sum hvu hj hg0 hgh (fun l hl => by rw [reindex_mul, h_loc_25116 l hl, reindex_inv_reindex_1])
  rw [← key, smul_smul, mul_inv_cancel_left]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem split_lie_equations_polynomial {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    witt_family_invariant ((1 : Matrix σ σ (witt_vector_ring p)) α) = assemble_polynomial_family (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold witt_family_invariant assemble_polynomial_family
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, lie_preservation_equations, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem split_lie_equations_zero_1 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 0 := by
  simp [split_two_indices]

private theorem split_index_lie_relation {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    matrix_absolute_value_condition_1 (lie_preservation_equations (split_two_indices σ α) : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  primitive_of_coordinate_one (l := split_two_indices σ α) (by simp)

private theorem smul_glued_coordinate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense]
    (S : DerivationEmbeddingInvariance D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (g : configuration_permutation_subgroup) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) (homogeneous_gluing_base_change a i) =
      S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ) a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

theorem finite_modular_property : modular_matrix_condition_23 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold theta_residue_matrix DerivationEmbeddingInvariance.exists_simultaneous_valuation_witness
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun α _ => ?_
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine PrimeLocalAnalysis.finset_sum_character_congr_1 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, split_lie_equations_polynomial m, R.Λ.int _ _ (split_lie_equations_zero_1 m α) (split_index_lie_relation m α) hj,
    R.val _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ (split_index_lie_relation m α) hj, hC p m E hE α]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
