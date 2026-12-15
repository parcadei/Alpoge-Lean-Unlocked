import P.CoordinateDerivationData_M72587
import P.EvalCompRename_M21405

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 eval_universal_eq_rename map_rename_universal_witt rename_mem_weight_filtration)

namespace has_nondegenerate_form

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι ι' κ κ' : Type} {K : Type} [Field K]

abbrev map_of_intertwining (n : ℕ) (f : ι → ι') : RelationTerm (fun _ : ι => n) → RelationTerm (fun _ : ι' => n) :=
  map_val_1 (h_loc_2562 := fun _ : ι => n) (dep := fun _ : ι' => n) f fun _ => rfl

theorem symbol_rename (f : ι → ι') (ρ₀ : MvPolynomial ι ℤ) :
    WittVector.map (rename (map_of_intertwining n f) : NormalizedMomentBounds p n ι →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] NormalizedMomentBounds p n ι').toRingHom (symbol p n ρ₀) =
      symbol p n (rename f ρ₀) := by
  rw [symbol, symbol, eval₂_comp_left, eval₂_rename]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l
    exact map_rename_universal_witt (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (h_loc_2562 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl) l

theorem map_val_eq (f : ι → ι') (x : MvPolynomial ι K) :
    rename (map_of_intertwining n f) (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K x) = disjoint_average_norm_dist_bounds p (fun _ : ι' => n) K (rename f x) := by
  have h : (rename (map_of_intertwining n f)).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K) = (disjoint_average_norm_dist_bounds p (fun _ : ι' => n) K).comp (rename f) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow]
    congr 1
    have := congrArg (fun w => WittVector.coeff w 0) (map_rename_universal_witt (p := p) (K := K) (h_loc_2562 := fun _ : ι => n)
      (dep := fun _ : ι' => n) (φ := f) (fun _ => rfl) l)
    simpa [WittVector.map_coeff] using this
  exact DFunLike.congr_fun h x

theorem padic_polynomial_atlas_bound (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (NormalizedMomentBounds p n ι)) (r' : κ' → WittVector p (NormalizedMomentBounds p n ι'))
    (hr : ∀ i j, rename (map_of_intertwining n f) ((r i).coeff j) = (r' (g i)).coeff j) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : κ => n) :
    rename (map_of_intertwining n f) (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r Q) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ' => n) r' (rename (map_of_intertwining n g) Q) := by
  have h : (rename (map_of_intertwining n f)).comp (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r) =
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ' => n) r').comp (rename (map_of_intertwining n g)) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_variable, rename_X, ev_variable]
    exact hr v.1.1 v.1.2
  exact DFunLike.congr_fun h Q

theorem moment_bounds_map_coeff (k : ℕ) (f : ι → ι') (g : κ → κ') (r : κ → WittVector p (NormalizedMomentBounds p n ι))
    (r' : κ' → WittVector p (NormalizedMomentBounds p n ι')) (hr : ∀ i j, rename (map_of_intertwining n f) ((r i).coeff j) = (r' (g i)).coeff j)
    (P : NormalizedMomentBounds p n ι) (hP : P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r) :
    rename (map_of_intertwining n f) P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r' := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hP
  refine Submodule.mem_map.2 ⟨rename (map_of_intertwining n g) Q, Submodule.mem_inf.2 ⟨?_, ?_⟩, (padic_polynomial_atlas_bound f g r r' hr Q).symm⟩
  · exact w_arith.A.rename_mem_weighted_submodule g (fun _ => rfl) (Submodule.mem_inf.1 hQ).1
  · exact rename_mem_weight_filtration (φ := g) (fun _ => rfl) (Submodule.mem_inf.1 hQ).2

theorem map_mem_submodule_mul_1 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    {M N : Submodule K A} {M' N' : Submodule K B} (hM : ∀ x ∈ M, φ x ∈ M') (hN : ∀ x ∈ N, φ x ∈ N')
    {x : A} (hx : x ∈ M * N) : φ x ∈ M' * N' := by
  have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) hx
  rw [Submodule.map_mul] at h
  exact mul_le_mul' ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hM y hy)
    ((Submodule.map_le_iff_le_comap (f := φ.toLinearMap)).2 fun y hy => hN y hy) h

theorem witt_transform_eq_symbol (ρ₀ : MvPolynomial ι ℤ) :
    eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (map (Int.castRingHom (AllDegreesForm_1.witt_vector_ring p)) ρ₀) =
      symbol p n ρ₀ := by
  rw [eval₂_map, symbol]
  congr 1
  exact RingHom.ext_int _ _

end has_nondegenerate_form

open has_nondegenerate_form in
theorem exists_nondegenerate_form : has_nondegenerate_form := by
  intro p _ n k ι ι' κ κ' f g ρ ρ' u u' e τ' γ hρ hu he φ
  have hφ : φ = rename (map_of_intertwining n f) := by
    have h := eval_universal_eq_rename (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (h_loc_2562 := fun _ : ι => n) (dep := fun _ : ι' => n) (φ := f)
      (fun _ => rfl)
    exact h
  have hr : ∀ i j, rename (map_of_intertwining n f) ((symbol p n (ρ i)).coeff j) = (symbol p n (ρ' (g i))).coeff j := by
    intro i j
    rw [hρ, ← symbol_rename f (ρ i), WittVector.map_coeff]
    rfl
  have hrel : ∀ P ∈ witt_coordinate_span_1 p n k ρ, φ P ∈ witt_coordinate_span_1 p n k ρ' := by
    intro P hP
    rw [hφ]
    exact map_mem_submodule_mul_1 _ (moment_bounds_map_coeff k f g _ _ hr) (fun x hx => rename_mem_weight_filtration (φ := f) (fun _ => rfl) hx) hP
  refine ⟨hrel, fun x => ?_, fun D P hP => ?_, fun P hP => ?_⟩
  · rw [hφ, padic_polynomial_hom, padic_polynomial_hom, map_val_eq, map_rename]
  · rw [hφ]
    exact rename_mem_weight_filtration (φ := f) (fun _ => rfl) hP
  · rw [hφ]
    have hr' : ∀ i j, rename (map_of_intertwining n f) ((eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (map (Int.castRingHom (AllDegreesForm_1.witt_vector_ring p)) (ρ i))).coeff j) =
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (map (Int.castRingHom (AllDegreesForm_1.witt_vector_ring p)) (ρ' (g i)))).coeff j := by
      intro i j
      rw [witt_transform_eq_symbol, witt_transform_eq_symbol]
      exact hr i j
    have hU : rename (map_of_intertwining n f) (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u)) =
        disjoint_average_norm_dist_bounds p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (f u)) := by
      rw [map_val_eq, rename_X]
    simp only [AllDegreesForm_1.weighted_poly_filtration, null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf, hu, he,
      pow_one] at hP ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    refine ⟨⟨rename_mem_weight_filtration (φ := f) (fun _ => rfl) h1, rename_mem_weight_filtration (φ := f) (fun _ => rfl) h2⟩, fun _ => ?_⟩
    refine map_mem_submodule_mul_1 _ (fun x hx => ?_) (fun x hx => rename_mem_weight_filtration (φ := f) (fun _ => rfl) hx) (h3 ())
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (moment_bounds_map_coeff k f g _ _ hr' z hz)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hU]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)

end w_arith.Flat
