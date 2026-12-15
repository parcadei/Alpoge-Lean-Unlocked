import P.PresentationBound_M80614
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.WeightSingle_M81211

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 eval_universal_eq_rename map_rename_universal_witt rename_mem_weight_filtration
  weight_rename_of_proportional weight_single_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem eval_comp_rename (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) (z : WittCoordinateLift p ι S) :
    ev K h_loc_2562 (fun k => z (φ k)) = (ev K dep z).comp (rename (map_val_1 φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, ev_variable]; rfl

private theorem rename_mem_weighted_submodule_1 (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : Pol_101 K h_loc_2562} (hQ : Q ∈ weighted_polynomial_submodule_1 p h_loc_2562 K (fun k => ω (φ k)) γ) :
    rename (map_val_1 φ h) Q ∈ weighted_polynomial_submodule_1 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ finrank_adjoin_le_card_of_galois_labels p ω _
  rw [weight_rename_of_proportional]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem prime_char_polynomial_average (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) K (map (Int.castRingHom K) f) =
      (aeval (exists_universal_support_polynomial p (presentation_bound r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (Pol_101 K (presentation_bound r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Pol_101 K (presentation_bound r m)) p := ExpChar.prime Fact.out
  have h : (disjoint_average_norm_dist_bounds p (presentation_bound r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K (presentation_bound r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (exists_universal_support_polynomial p (presentation_bound r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, disjoint_average_norm_dist_bounds, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem translated_relation_mem_submodule (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) (padic_matrix_set_transform p) (map (Int.castRingHom _) (w_arith.translated_modular_norm.rel r j)) ∈
      bounded_presentation_submodule p (padic_matrix_set_transform p) r m k := by
  have : CharP (padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (padic_matrix_set_transform p)).injective p
  let v : RelationTerm fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 (padic_matrix_set_transform p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [weight_single_1, exists_monic_division_degree_bound]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, exists_weighted_homogeneous_monic_relation]
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [prime_char_polynomial_average, AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem box_slices_eq_rename :
    box_slices p K d r m i = rename (map_val_1 (fun y : w_arith.translated_modular_norm.IntegralLieBracketBasis r => (y, i)) (h_loc_2562 := presentation_bound r m)
      (dep := presentation_multiindex d r m) fun _ => rfl) :=
  eval_universal_eq_rename (p := p) _

private theorem support_polynomial_slice (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    WittVector.map (box_slices p K d r m i).toRingHom (exists_universal_support_polynomial p (presentation_bound r m) K y) =
      exists_universal_support_polynomial p (presentation_multiindex d r m) K (y, i) := by
  rw [box_slices_eq_rename]
  exact map_rename_universal_witt _ y

private theorem rename_triple_witt_coordinates :
    WittCoordinateLift.map (box_slices p K d r m i : Pol_101 K (presentation_bound r m) →+* Pol_101 K (presentation_multiindex d r m))
      (triple_witt_coordinates p K r m) = fun j => presentation_polynomial_lift p K d r m (j, i) := by
  funext j
  unfold WittCoordinateLift.map triple_witt_coordinates presentation_polynomial_lift
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact support_polynomial_slice p K d r m i y

end Copy

theorem map_box_slice_le (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (bounded_presentation_submodule p (padic_matrix_set_transform p) r m k).map (box_slices p (padic_matrix_set_transform p) d r m i).toLinearMap ≤
      multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := map_val_1 (fun j : Fin 7 => (j, i)) (h_loc_2562 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨rename_mem_weighted_submodule_1 (ω := 1) _ _ hA.1, rename_mem_weight_filtration (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_coordinate_eval,
    rename_triple_witt_coordinates, eval_comp_rename (h_loc_2562 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem average_norm_rename (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) :
    box_slices p _ d r m i (disjoint_average_norm_dist_bounds p (presentation_bound r m) _ f) =
      disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (box_slices p (padic_matrix_set_transform p) d r m i).comp (disjoint_average_norm_dist_bounds p (presentation_bound r m) _) =
      (disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow,
      ← support_polynomial_slice p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem box_slices_mem_filtration (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (x :
    ℝ)
    (Q : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hQ : Q ∈ weight_filtration_1 p (presentation_bound r m) _ τ x) :
    box_slices p _ d r m i Q ∈ weight_filtration_1 p (presentation_multiindex d r m) _ (fun y => τ y.1) x := by
  rw [box_slices_eq_rename]
  exact rename_mem_weight_filtration (ω := fun y : w_arith.translated_modular_norm.IntegralLieBracketBasis r × Fin d => τ y.1) _ hQ

end ExplicitBounds_1.PolynomialDegree_4
