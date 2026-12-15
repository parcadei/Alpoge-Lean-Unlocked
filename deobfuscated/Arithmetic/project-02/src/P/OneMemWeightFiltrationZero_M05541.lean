import P.CoordinateDerivationData_M72587
import P.MemWeightFiltrationMono_M72696
import P.PolynomialDependenceConditionHolds_M46725
import P.PrimeFieldConditionHolds_M57867
import P.PrimeFieldPolynomialLaw_M47393

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

namespace mv_polynomial_system_condition_1

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem padic_transform_rename {ι ι' : Type} (f : ι → ι') :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => exists_universal_support_polynomial p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (f l)) =
      rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← prime_field_polynomial_law p (PrimeLocalAnalysis.padic_matrix_set_transform p) _ ι ι' n f (exists_universal_support_polynomial p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G, eval_elimination_coordinate]

theorem padic_bounds_rename {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) h) =
      disjoint_average_norm_dist_bounds p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename f h) := by
  have e : (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact prime_field_condition_holds p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem padic_polynomial_hom_rename {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f (padic_polynomial_hom p n g) = padic_polynomial_hom p n (rename f g) := by
  rw [padic_polynomial_hom, padic_polynomial_hom, padic_bounds_rename, map_rename]

theorem rename_padic_polynomial_comp {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : NormalizedMomentBounds p n ι) :
    rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n g (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f Q) = rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (g ∘ f) Q := by
  simp only [rename_polynomial_variables]
  exact rename_rename _ _ Q

theorem padic_polynomial_hom_mul {ι : Type} (a b : MvPolynomial ι ℤ) : padic_polynomial_hom p n (a * b) = padic_polynomial_hom p n a * padic_polynomial_hom p n b := by
  simp only [padic_polynomial_hom, map_mul]

theorem padic_polynomial_hom_sub {ι : Type} (a b : MvPolynomial ι ℤ) : padic_polynomial_hom p n (a - b) = padic_polynomial_hom p n a - padic_polynomial_hom p n b := by
  simp only [padic_polynomial_hom, map_sub]

theorem padic_polynomial_hom_sum {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    padic_polynomial_hom p n (∑ i ∈ s, a i) = ∑ i ∈ s, padic_polynomial_hom p n (a i) := by
  simp only [padic_polynomial_hom, map_sum]

theorem one_mem_weight_filtration_zero_1 {ι : Type} (ω : ι → ℝ) :
    (1 : NormalizedMomentBounds p n ι) ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω 0 := by
  simpa using pow_mem_weight_filtration_4 (p := p) (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω 0)) 0

theorem fin_prod_mem_weight_filtration_mul {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → NormalizedMomentBounds p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_weight_filtration_add_2 (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem padic_transform_mem_weight_filtration (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) g ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [disjoint_average_norm_dist_bounds, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (h a ha) ?_)
  refine fin_prod_mem_weight_filtration_mul ω a.support _ _ fun l _ => ?_
  have hX := witt_span_polynomial_reduction.lifted_variable_mem_weight_filtration_one (p := p) hn ω l
  rw [disjoint_average_norm_dist_bounds, aeval_X] at hX
  exact pow_mem_weight_filtration_4 hX (a l)

theorem mul_mem_mul_weight_filtration {ι : Type} (A : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (NormalizedMomentBounds p n ι)) {a b c : ℝ} {x y : NormalizedMomentBounds p n ι}
    (hx : x ∈ A * weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 a) (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v wed_100 => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => witt_span_polynomial_reduction.mem_weight_filtration_mono_2 hab (mul_mem_weight_filtration_add_2 hu' hv')) wed_100)) h

theorem witt_associated_submodule_mono {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : WittCoordinateLift p κ (NormalizedMomentBounds p n ι)) :
    associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r ≤ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (by exact_mod_cast hk) hQ)

theorem imaginary_part_transform_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end mv_polynomial_system_condition_1

open mv_polynomial_system_condition_1 in
theorem padic_polynomial_reduction : polynomial_size_condition_3 := by
  intro h_loc_24907 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 h_ne_zero_669 h_loc_16258 h_loc_15601 h_le_990 h_loc_4980 hh
  classical
  have val_151 : 1 ≤ k' := by omega
  have h0 := h_loc_24907 p n k ι (combined_index_type ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, universal_coordinate_substitution, extended_equations, rename_rename]) rfl rfl
  have h1 := h_loc_24907 p n k' (Ext ι Φ Ψ) (combined_index_type ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (extended_equations c.ρ c.Λ c.μ c.use) (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [padic_transform_rename (Sum.inl ∘ Sum.inl)] at h0
  rw [padic_transform_rename Sum.inl] at h1
  obtain ⟨h_mem_1283, -, h_loc_21260, -⟩ := h0
  obtain ⟨-, -, -, h_arg_7433⟩ := h1
  rw [h_ne_zero_669] at h_arg_7433
  have hb1 : ∀ a : combined_index_type ι Φ Ψ, padic_polynomial_hom p n (X a) ∈ weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
    fun a => by rw [padic_polynomial_hom, map_X]; exact witt_span_polynomial_reduction.lifted_variable_mem_weight_filtration_one hn 1 a
  have h_loc_13544 : ∀ a : combined_index_type ι Φ Ψ, padic_polynomial_hom p n (X a) ∈ weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (τ a) :=
    fun a => by rw [padic_polynomial_hom, map_X]; exact witt_span_polynomial_reduction.lifted_variable_mem_weight_filtration_one hn τ a
  have hΛ : ∀ f, padic_polynomial_hom p n (c.Λ f) ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
      weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨exists_weighted_homogeneous_monic_relation, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨padic_transform_mem_weight_filtration hn _ _ _ fun a ha => ?_, padic_transform_mem_weight_filtration hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans exists_weighted_homogeneous_monic_relation
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have coefficient_norm_4 : ∀ f, padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.Λ f)) ∈
      weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := fun f => by
    rw [← padic_polynomial_hom_rename]
    exact h_loc_21260 _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have h_loc_4608 : ∀ f, padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.Λ f)) ∈
      weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (t * c.lam f) := fun f => by
    rw [← padic_polynomial_hom_rename]
    exact (polynomial_dependence_condition_holds p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (combined_index_type ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, h_loc_16258, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have h_mem_2487 : padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) = padic_polynomial_hom p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, padic_polynomial_hom p n (X (.inr (.inr f))) * padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.Λ f)) := by
    rw [omega, padic_polynomial_hom_mul, padic_polynomial_hom_sum]
    simp only [padic_polynomial_hom_mul]
  have h_loc_5753 : padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) ∈ weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * k + 2 : ℕ) := by
    rw [h_mem_2487]
    refine witt_span_polynomial_reduction.mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (hb1 _) (Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (hb1 _) (coefficient_norm_4 f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h_loc_7260 : padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) ∈ weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ ((W + 1) * t) := by
    rw [h_mem_2487]
    have h_loc_5629 : ∀ f, padic_polynomial_hom p n (X (.inr (.inr f))) * padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.Λ f)) ∈
        weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (W * t) := fun f =>
      witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (h_loc_4980 f) (h_loc_13544 _)) (h_loc_4608 f))
    refine witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 (h_loc_13544 _) (Submodule.sum_mem _ fun f _ => h_loc_5629 f))
    rw [h_loc_15601]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨h_loc_5753, h_loc_7260⟩, ?_⟩
  set T := associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j i)) ⊔
    weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have hlo_102 : ∀ P, c.invariant_moment_condition p P → padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) * rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n
      (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) P ∈ T * weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, h_arg_13052, h_loc_23105⟩ := exists_weighted_polynomial_approximation p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => h_loc_16258 l) h_loc_15601 (fun f ψ => h_le_990 f ψ) hP.1 hP.2
    have hN1 := h_arg_7433 _ hN
    have h_loc_4097 : rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : Ext ι Φ Ψ → combined_index_type ι Φ Ψ)
        (padic_polynomial_hom p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, padic_polynomial_hom p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          exists_countable_compatible_extension p n (R f ψ)) =
        padic_polynomial_hom p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          padic_polynomial_hom p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, padic_polynomial_hom_rename, rename_X, witt_span_polynomial_reduction.compatible_extension_types, rename_padic_polynomial_comp]
    have hD : ∀ f, rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ)
        (padic_polynomial_hom p n (c.Λ f) * P - ∑ ψ ∈ c.use f, padic_polynomial_hom p n (c.μ f ψ) * R f ψ) =
        padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.Λ f)) *
          rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.μ f ψ)) *
          rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, padic_polynomial_hom_rename]
    have hr : ∀ f, ∀ ψ ∈ c.use f, padic_polynomial_hom p n (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        padic_polynomial_hom p n (X (.inr (.inl 4))) * padic_polynomial_hom p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          padic_polynomial_hom p n (X (.inr (.inr f))) * padic_polynomial_hom p n (rename (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [universal_coordinate_substitution, if_pos hψ, padic_polynomial_hom_sub, padic_polynomial_hom_mul]
    rw [h_mem_2487, imaginary_part_transform_identity (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => padic_polynomial_hom p n (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← h_loc_4097]
    have h_loc_9289 : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun i => symbol p n (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (witt_associated_submodule_mono (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := h_mem_1283 _ (h_arg_13052 f)
      have hx' : _ ∈ T * weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (h_loc_9289 ha) hb) hx
      rw [show ∀ a b d : NormalizedMomentBounds p n (combined_index_type ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact mul_mem_mul_weight_filtration T hx' (mul_mem_weight_filtration_add_2 (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (witt_span_polynomial_reduction.padic_symbol_transform hn k' val_151 _ _)) ?_
      exact witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (hb1 _) (h_loc_21260 _ _ (h_loc_23105 f ψ hψ)))
    · rw [mul_comm (padic_polynomial_hom p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (combined_index_type ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (witt_span_polynomial_reduction.mem_weight_filtration_mono_2 (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have h_loc_16210 : disjoint_average_norm_dist_bounds p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → combined_index_type ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [padic_bounds_rename, rename_rename, hx]
  rw [h_loc_16210]
  suffices hS : ∀ y ∈ Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {P | c.invariant_moment_condition p P} * weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k,
      padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) * rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) y ∈
        T * weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => padic_polynomial_hom p n (omega (Ψ := Ψ) c.Λ) *
      rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl ∘ Sum.inl : ι → combined_index_type ι Φ Ψ) (m * q) ∈
        T * weight_filtration_1 p (fun _ : combined_index_type ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact mul_mem_mul_weight_filtration T (hlo_102 P hP) (h_loc_21260 _ _ hq) (by push_cast; linarith)

end w_arith.Flat
