module

public import P.FgAdjoinAndIsTranscendenceBasis_M58807
public import P.FiniteDimensionalOfModularInvariance_M43096
public import P.ExtendDerivationFamily_M14086
public import P.PlaneInterpolationBound_M58280
public import P.ModularKernelSwap_M57704
public import P.MdifferentiableModularDiscriminant_M91822

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private theorem det_reduce_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem generated_function_algebra_mul_sl (g : SL(2, ℤ)) (hψ : ψ.GeneratedFunctionAlgebra t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := by
  exact hψ.height_estimate_of_quartic_duplication g

private theorem reduced_matrix_inverse_identities (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem generated_algebra_of_transform (hψ : ψ.GeneratedFunctionAlgebra t) : ψ.uniform_basis_bound_adjugate.GeneratedFunctionAlgebra t := by
  exact hψ.exists_spanning_families_of_power_bound

private theorem q_coeff_eq_zero_of_has_sum_zero {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem q_expansion_unique {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (q_coeff_eq_zero_of_has_sum_zero hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem mem_span_of_expansion {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : has_fourier_expansion_2 p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine q_expansion_unique hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

omit [Fact p.Prime] in
private theorem has_sum_bilinear_right_series {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_left_series {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private theorem mdifferentiable_double_sum {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def unit_torsion_equiv : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem lattice_equiv_coe (k l : ℕ) :
    unit_torsion_equiv (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [unit_torsion_equiv]

private noncomputable def augmented_coordinate_array (S : PairedCoordinateIndices p → MvPowerSeries (Fin 2) (prime_complex_subring p))
    (ψ : PairedCoordinateIndices p) (k l : ℕ) : prime_complex_subring p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem modular_expansion_condition_1.kernel_series_criterion (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) :
    ∃ (cusp_norm_bounds : PairedCoordinateIndices p → ℕ → ℍ → ℂ) (S : PairedCoordinateIndices p → MvPowerSeries (Fin 2) (prime_complex_subring p))
      (K r : ℕ) (e : Fin r ≃ {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1)) (n : ℕ)
      (m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p) (R : PairedCoordinateIndices p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → represents_bivariate_expansion A (two_variable_modular_kernel c ψ m₀ N₀) (S ψ) ∧
        (∀ k, has_fourier_expansion_2 p A (cusp_norm_bounds ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            prime_complex_subring p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, cusp_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            paired_residue_value c ψ m₀ N₀ then 0
          else cusp_norm_bounds ψ ((k : ℤ) - (paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            paired_residue_value c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.uniform_basis_bound_adjugate)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * cusp_norm_bounds (e i).1.1 (e i).2 τ₁ *
          cusp_norm_bounds (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => cusp_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => cusp_norm_bounds ψ.uniform_basis_bound_adjugate l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
          R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨cusp_norm_bounds, S, hS⟩ := H.exists_matrix_power_series hp ht hA
  have h_loc_23022 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k,
      has_fourier_expansion_2 p A (cusp_norm_bounds ψ k) fun j => (augmented_coordinate_array S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have h_loc_20919 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, has_fourier_expansion_2 p A (fun τ => cusp_norm_bounds ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := generated_function_algebra_mul_sl g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [PairedCoordinateIndices.residue_action_assoc, reduced_matrix_inverse_identities, PairedCoordinateIndices.one_mul_paired_coordinates] at h
    by_cases hk : (k : ℤ) < paired_residue_value c ψ m₀ N₀ -
        paired_residue_value c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => cusp_norm_bounds ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => cusp_norm_bounds ψ k (g • τ)) = cusp_norm_bounds ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (paired_residue_value c ψ m₀ N₀ -
            paired_residue_value c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have h_loc_13319 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, cusp_norm_bounds ψ k (g • τ) = cusp_norm_bounds ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, PairedCoordinateIndices.one_mul_paired_coordinates, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × ℕ → ℍ → ℂ := fun x => cusp_norm_bounds x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    finite_dimensional_of_modular_invariance (p := p) f A (fun x g => h_loc_20919 x.1.1 x.1.2 g x.2)
      (fun x g hg τ => h_loc_13319 x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, h_subset_80, h_arg_2178, h_linIndep_55⟩ := exists_linearIndependent ℂ (Set.range f)
  have h_finite_41 : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (h_subset_80 x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype h_linIndep_55
    exact Set.finite_coe_iff.mp hli.finite
  have h_exists_156 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => h_subset_80 ha
  choose idx hidx using h_exists_156
  set K : ℕ := h_finite_41.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with h_loc_10744
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (h_finite_41.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1))) ≃
      {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => cusp_norm_bounds (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1))) → ℕ → prime_complex_subring p :=
    fun i j => augmented_coordinate_array S (e i).1.1 (e i).2 j
  have hb : ∀ i, has_fourier_expansion_2 p A (b i) fun j => (β i j : ℂ) :=
    fun i => h_loc_23022 _ (e i).1.2 _
  have hlo_136 : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := h_arg_2178 ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have height_bihomogeneous_le : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, (fun l => (augmented_coordinate_array S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => mem_span_of_expansion hb (h_loc_23022 ψ hψ k) (hlo_136 (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k l,
      augmented_coordinate_array S ψ k l = augmented_coordinate_array S ψ.uniform_basis_bound_adjugate l k := by
    intro ψ hψ k l
    have h_loc_7442 : ψ.uniform_basis_bound_adjugate.GeneratedFunctionAlgebra t := generated_algebra_of_transform hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (prime_complex_subring p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.uniform_basis_bound_adjugate)
    have hS' : represents_bivariate_expansion A (two_variable_modular_kernel c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ h_loc_7442).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.modular_kernel_swap hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := represents_bivariate_expansion.plane_interpolation_bound (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold augmented_coordinate_array
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ l, (fun k => (augmented_coordinate_array S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := height_bihomogeneous_le ψ.uniform_basis_bound_adjugate (generated_algebra_of_transform hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := matrix_span_of_row_col_conditions β
    (fun x : {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} => augmented_coordinate_array S x.1) (fun x k => height_bihomogeneous_le x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : PairedCoordinateIndices p → Fin _ → Fin _ → prime_complex_subring p :=
    fun ψ => if h : ψ.GeneratedFunctionAlgebra t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * augmented_coordinate_array S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have h_lt_825 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (augmented_coordinate_array S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : prime_complex_subring p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : PairedCoordinateIndices p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have form_nonneg_of_mem : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_loc_16145 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = cusp_norm_bounds ψ k τ := by
    intro ψ hψ k τ
    have h1 := (has_sum_bilinear_right_series hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (augmented_coordinate_array S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [h_lt_825 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((h_loc_23022 ψ hψ k).2 τ))
  have h_loc_15174 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = cusp_norm_bounds ψ.uniform_basis_bound_adjugate l τ := by
    intro ψ hψ l τ
    have h1 := (has_sum_bilinear_left_series hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (augmented_coordinate_array S ψ.uniform_basis_bound_adjugate l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, h_lt_825 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((h_loc_23022 _ (generated_algebra_of_transform hψ) l).2 τ))
  have h_loc_24322 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => cusp_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_left_series hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← h_loc_16145 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have h_loc_12141 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => cusp_norm_bounds ψ.uniform_basis_bound_adjugate l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (has_sum_bilinear_right_series hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← h_loc_15174 ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have h_loc_19040 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modular_discriminant τ₁ ≠ modular_discriminant τ₂ → R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (unit_torsion_equiv.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * cusp_norm_bounds ψ k τ₂)) (fun k => by
        have h0 := ((h_loc_23022 ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, lattice_equiv_coe, augmented_coordinate_array, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (h_loc_24322 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have wed_100 := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [wed_100]
    ring
  have h_le_3771 : ∀ ψ : PairedCoordinateIndices p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (mdifferentiable_double_sum fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (mdifferentiable_double_sum fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨cusp_norm_bounds, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, h_loc_24322 ψ hψ, h_loc_12141 ψ hψ,
    H.modular_kernel_eq_near_cusp hψ (h_le_3771 ψ).1 (h_le_3771 ψ).2 (h_loc_19040 ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ form_nonneg_of_mem _

theorem modular_expansion_condition_1.exists_fourier_family (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ)
      (m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p) (R : PairedCoordinateIndices p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, has_fourier_expansion_2 p A (b i) fun k => β i k) ∧
      (∀ (ψ : PairedCoordinateIndices p) τ₁ τ₂, ψ.GeneratedFunctionAlgebra t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
        R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨cusp_norm_bounds, S, K, r, e, n, m, R, hn, h⟩ := H.kernel_series_criterion hF hp ht hA
  refine ⟨r, fun i => cusp_norm_bounds (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end PrimeValuations.E
