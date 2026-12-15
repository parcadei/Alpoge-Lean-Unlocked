import P.LiftedFieldBasisOfWitt_M62413
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace is_square_mod_prime

variable {p : ℕ} [Fact p.Prime]

theorem inverse_frobenius_iterate_cancels_power (j : ℕ) (s : padic_matrix_set_transform p) :
    (frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem coeff_iterate_frobenius_1 (k j : ℕ) (x : witt_vector_ring p) :
    ((WittVector.frobenius : witt_vector_ring p →+* witt_vector_ring p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem inverse_frobenius_coefficient_formula {m D j : ℕ} (hj : j ≤ m) {x z : witt_vector_ring p}
    (hx : (WittVector.frobenius : witt_vector_ring p →+* witt_vector_ring p)^[D + m] x = z) :
    pam_100 D ((frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [pam_100, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    coeff_iterate_frobenius_1, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, inverse_frobenius_iterate_cancels_power]

theorem cast_residue_prime_power {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : witt_vector_ring p) =
    (p : witt_vector_ring p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem lifted_field_basis_of_witt [NeZero p] (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [residue_basis_matrix] at h0

variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ξ : local_measure_index W n}
  {V : Bool → characteristic_locus → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → Sig_100 W.M}

theorem residue_basis_product_pairing (hU : signed_level_realization_condition_1 ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × padic_matrix_set_transform p)) (y : witt_vector_ring p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (unit_action_hom (l.map fun q => residue_unit L D q.1 (pam_100 D q.2)).prod • ξ V
        (residue_basis_matrix y) a)
      (ξ V (residue_basis_matrix (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SquareCornerBounds.exists_root_reflection_matrix _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_le_6526 h_loc_679
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : witt_vector_ring p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_le_6526.smul _).trans h_loc_679

end is_square_mod_prime

open is_square_mod_prime in
theorem square_mod_prime : is_square_mod_prime := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → padic_matrix_set_transform p := fun j => (frobeniusEquiv (padic_matrix_set_transform p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := residue_basis_product_pairing hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_ring p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [cast_residue_prime_power j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have matrix_vector_perturbation_expansion : ξ V (residue_basis_matrix (y + z)) a =
      ξ V (residue_basis_matrix (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_ring p) ^ i)) a := by
    refine hT.congr V _ _ a hV (lifted_field_basis_of_witt _) fun _ b => ?_
    cases b
    · simp [residue_basis_matrix]
    · simpa [residue_basis_matrix, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [matrix_vector_perturbation_expansion, ← sum_eq]
  convert hD using 3
  rw [lie_weight_condition_of_integral_eigenvalues, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, inverse_frobenius_coefficient_formula (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p o : ℕ}

private theorem uniformization_reindex [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) := by
  have h := (uniformization_of_basis_images (ι := ι) (1 : fib_100 p o) 2).comp
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, Equiv.arrowCongr, finTwoEquiv]

private theorem binary_residue_family_eq (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => exists_valuation_comparison_family ι (lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o)) false
      (exists_valuation_comparison_family ι (∑ k : Bool, (if k then z else 1) • lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o)) =
      binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, exists_valuation_comparison_family, PrimeLocalAnalysis.form_add_period, PrimeLocalAnalysis.gram_form_smul]
  cases b <;> simp [binary_residue_family, add_comm]

private theorem gluing_pair_base_change (z : ZMod (p ^ (o + 1))) :
    homogeneous_gluing_base_change (lie_preservation_equations 0 + z • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o) (o + 1) =
             map_aeval_eq_zero_of_ker_le (∑ k : Bool, (if k then z else 1) • lie_preservation_equations k.toNat : weighted_polynomial_submodule_of_lattice_pairs p o) := by
  simp [homogeneous_gluing_base_change, map_aeval_eq_zero_of_ker_le, add_comm]

theorem prime_modular_relation : modular_prime_condition_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨uniformization_reindex ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, exi_145⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.energy_gap_le_perturbed_norm_sq z).map hφ := by
    refine Sig_100.ext ?_ ?_
    · rw [up]
      change _ = induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq z).up
      rw [EquivariantPrimeFamily.base_change_linear_combination, induced_element_map, val _ (.inl (homogeneous_base_change_fg _ _)), gluing_pair_base_change]
      rfl
    · rw [exi_145]
      change _ = induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq z).exi_145
      rw [EquivariantPrimeFamily.energy_gap_descent_eq_zeta, induced_element_map, val _ (.inr (hyp_satisfies_condition _ _))]
      rfl
  rw [← hNX, ← binary_residue_family_eq ι z]
  exact hN

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem weighted_family_initial_value {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) := by
  have h := PrimeLocalAnalysis.siegel_uniformization_1.comp (uniformization_of_basis_images (ι := ι) (1 : fib_100 p o) 2)
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, Equiv.arrowCongr, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] <;> rfl

theorem prime_residue_identity_2 : prime_residue_bound_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have height_linear_forms_le : ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up = S.G (recursive_weight_bound U) (o + 1) (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) := by
    show induced_element_map hφ (X.energy_gap_le_perturbed_norm_sq 0).up = _
    rw [X.base_change_linear_combination, zero_smul, add_zero]
    refine (hX _ (.inl (homogeneous_base_change_fg _ _))).trans ?_
    rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl]
  rw [height_linear_forms_le]
  have hE : siegel_uniformization_1 fun ω (_ : Unit) => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) ω :=
    PrimeLocalAnalysis.siegel_uniformization_1.comp (uniformization_of_residue_condition weighted_integer_admissible) (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.funUnique Unit _).symm)
  have h_loc_8305 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 β ω) =
      fun _ => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) := by
    funext α ω
    simp [binary_residue_family]
  have hframe : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have positive_matrix_family_data := hξ.2.pull (A := Unit) (σ := Unit)
    (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (weighted_family_initial_value ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_loc_8305 α) ω]; exact hE) hframe
  have height_bihomogeneous_le : (1 : Matrix Unit Unit (witt_vector_ring p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → witt_vector_ring p) = residue_basis_matrix 0 := by
    ext _ b
    cases b <;> simp [residue_basis_matrix]
  have hbase : ξ (fun _ : Unit => exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (1 : Matrix Unit Unit (witt_vector_ring p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (recursive_weight_bound U) (o + 1) (o + 1) (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.eval_single_eq_coordinate ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → characteristic_locus → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (witt_vector_ring p)) (Pi.single ((), Fin.last o) 1)) h_loc_8305.symm).trans
        (positive_matrix_family_data.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (witt_vector_ring p) =>
    ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) height_bihomogeneous_le

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

section Blocks
open Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Dg : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
include ok

private theorem smul_glued_coordinate {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) =
        S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

private theorem block_witt_pairing_eq_zero {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : WeightedIrreducibilityBounds p m}
    {N' : WeightedIrreducibilityBounds p m'}
    (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') : matrix_family_bilinear_form (S.blo_106 (recursive_weight_bound U) lam ι N) (S.blo_106 (recursive_weight_bound U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.witt_lift_supported_on_prime_indices ok hN
  let ⟨_, _, finset_condition_4⟩ := S.witt_lift_supported_on_prime_indices ok hN'
  PrimeLocalAnalysis.bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges h _ _ _ _) (S.witt_lift_supported_on_prime_indices ok hN).1 on finset_condition_4

variable [NeZero p]

private theorem truncated_valuation_witness {m n : ℕ} (hm : m < n) {L : characteristic_locus → ZMod (p ^ n)}
    (hL : siegel_uniformization_1 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (recursive_weight_bound U) (m + 1) (i + 1) (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (m + 1) ∘ L) =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.eval_single_eq_coordinate ok.pf hL, ← S.filtration_up_trans (Nat.succ_le_succ hi) hm]

private def residue_coordinate_data {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : siegel_uniformization_1 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, prime_power_lift_condition_reindex g (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) ∘ E (β, b))
    (Ω : σ → Fin_101.{0} (padic_matrix_set_transform p)) (X : ∀ β, EquivariantPrimeFamily (j β) (Ω β) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : ∀ β, (Ω β).toint_102.Hom W.M.toint_102) (hφ : ∀ β, Fin_101.is_measure_preserving (φ β))
    (e : ∀ β N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators (φ β) (hφ β Unit) ((X β).ζ N) = S.blo_106 (recursive_weight_bound U) lam (ι β) N) :
    ResidueMeasureFamily (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) j E :=
  have val : ∀ β N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.ratio_multiplier_eq g)) Unit)
      ((X β).ζ N) =
      g • S.blo_106 (recursive_weight_bound U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), eta_100 := fun β => (hφ β).comp (W.ratio_multiplier_eq g)
    ske_100 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', bilinear_form_smul_invariant_1]
      exact block_witt_pairing_eq_zero S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    residue_index_condition := fun β y i hi => by
      rw [val β _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ g (linear_combination_absolute_value _) (Nat.succ_le_succ hi),
        ← truncated_valuation_witness S ok (hj β) (uniformization_linear_combination_1 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [exists_valuation_comparison_family, form_add_period, gram_form_smul, gram_single_eq, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        PrimeLocalAnalysis.residue_reduction_add (hj β), PrimeLocalAnalysis.reduce_prime_pow_mul (hj β), Z, X]
    rational_field_element := fun β i hi => by
      rw [val β _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ g second_absolute_value_condition (Nat.succ_le_succ hi),
        ← truncated_valuation_witness S ok (hj β) (uniformization_true hE β) hi, exists_valuation_comparison_family, gram_single_eq, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem lifted_field_basis_of_witt (z : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [residue_basis_matrix] at this

private theorem lifted_field_basis_witt_row {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_ring p) :
    IntegralDifferentialBasis (witt_coordinate_row β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [witt_coordinate_row] at this

private def exists_independent_subfamily_span_eq {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem residue_basis_mul_eq_witt_row {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_ring p) :
    residue_basis_matrix z * (exists_independent_subfamily_span_eq β).map (Int.cast : ℤ → witt_vector_ring p) = witt_coordinate_row β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, residue_basis_matrix, witt_coordinate_row, exists_independent_subfamily_span_eq, h]

private theorem sum_basis_coordinates {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → characteristic_locus → ZMod q)
    (b : Bool) (ω : characteristic_locus) : ∑ α, ((exists_independent_subfamily_span_eq β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [exists_independent_subfamily_span_eq]

end Action

theorem prime_modular_criterion : modular_prime_hypothesis := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree polynomial_bound_of_height_one ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_reindex_disjoint_dependencies hj hE
  choose Ω X φ hφ e using fun β => S.indexed_lift_measure_bound hU hI ok (j β) (ι β)
  refine ⟨residue_coordinate_data S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨coordinate_values, h_loc_11991⟩ := full (j β)
  obtain ⟨c, hc⟩ := polynomial_bound_of_height_one (j β) coordinate_values (ι β) (Ω β) (X β) (φ β) (hφ β) h_loc_11991 (e β) z
  have int_109 : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω) := uniformization_reduce_pow hE fun _ => hj β
  have h_loc_7251 : siegel_uniformization_1 fun ω b => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E (β, b) ω) :=
    int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_loc_7363 : ∀ b ω, binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b
      (g.1.symm ω) =
      PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [binary_residue_family, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_single_eq] using this
  have hV0 : siegel_uniformization_1 fun ω b => binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β)))
      (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b ω := by
    convert h_loc_7251.prime_power_lift_condition_reindex g⁻¹ using 1
    funext ω b
    simp [← h_loc_7363, Equiv.Perm.inv_def]
  have rhs : ξ E (witt_coordinate_row β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • coordinate_values (binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0) (residue_basis_matrix z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (witt_coordinate_row β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) (witt_coordinate_row β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ coordinate_values hξ h_loc_11991 E (witt_coordinate_row β z) hE (lifted_field_basis_witt_row β z) trivial).symm
      _ = coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω))
          (residue_basis_matrix z * (exists_independent_subfamily_span_eq β).map (Int.cast : ℤ → witt_vector_ring p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [residue_basis_mul_eq_witt_row]
      _ = coordinate_values (fun b ω => ∑ α, ((exists_independent_subfamily_span_eq β b α : ℤ) : ZMod (p ^ (j β + 1))) * PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1)
          (E α ω))
          (residue_basis_matrix z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_loc_11991.2.pull _ _ _ _ int_109
              (by convert h_loc_7251 using 1; funext ω b; exact sum_basis_coordinates β
                    (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) b ω) (lifted_field_basis_of_witt z)).symm
      _ = coordinate_values (fun b => prime_power_lift_condition_reindex g (binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β)))
          (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b))
          (residue_basis_matrix z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_basis_coordinates β (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) b ω).trans
              (h_loc_7363 b ω).symm
      _ = _ := (h_loc_11991.2.modular_action_equivariance _ _ _ g hV0 (lifted_field_basis_of_witt z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have mab_100 := (square_corner_bounds_map_iff (W.ratio_multiplier_eq g)).2 (hD x hx)
  rw [induced_map_units_smul (W.ratio_multiplier_eq g), map_lie_weight_condition _ _ (W.ratio_multiplier_eq g)] at mab_100
  beta_reduce
  rw [rhs]
  exact mab_100

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
