import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.FiniteDerivationApply_M83289
import R.IterateCoordinateIdealSucc_M82008
import R.IterateIdealSucc_M70167
import R.LeIdealTransform_M25312

namespace SchemeGeometry_7
namespace PolynomialGeometry

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem coordinate_ideal_sup_le {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    coordinate_ideal_of_ideal k ι S h (⨆ j, F j) ≤ ⨆ j, coordinate_ideal_of_ideal k ι S h (F j) := by
  refine coordinate_ideal_le_1 k ι S h (iSup_mono fun j => ideal_le_coordinate_ideal k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      coordinate_derivation_2 k ι S h x ∈ ⨆ j, coordinate_ideal_of_ideal k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => coordinate_ideal_of_ideal k ι S h (F j)) j
      (derivative_mem_coordinate_ideal k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem coordinate_ideal_isup_le (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    coordinate_ideal_of_ideal k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, coordinate_ideal_of_ideal k ι S h (F i) :=
  (coordinate_ideal_sup_le k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => coordinate_ideal_sup_le k ι S h (fun _ : i ≤ n => F i))

end Lattice

section AnalyticLocalSection

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem coordinate_map_off_index
    (h_arg_8616 : s ∈ T)
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_loc_16353 : h ∈ T) (h_loc_3445 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iterate_ideal_operation k i J))
    (i : ℕ) (hi : i < m) :
    coordinate_ideal_of_ideal k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine coordinate_ideal_le_1 k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have blo_104 : Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (iterate_ideal_operation k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (relative_ideal_transform_1 k (iterate_ideal_operation k i J)) ≤
      Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← iterate_ideal_succ]
    exact le_of_eq h2.symm
  exact coordinate_map_regular_element k ι S S₁ φ T s combine_arithmetic_bounds hs hout hnzd h h_loc_16353 h_loc_3445
    (iterate_ideal_operation k i J) (L i) (L (i + 1)) (m - i - 1) blo_104 hD g hg

theorem coordinate_change_off_index
    (h_loc_23778 : s ∈ T)
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_loc_16353 : h ∈ T) (h_loc_3445 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iterate_ideal_operation k i J))
    (l : ℕ) (hl : l ≤ m) :
    iterate_coordinate_ideal k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [iterate_coordinate_ideal_zero]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [iterate_coordinate_ideal_succ]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (coordinate_ideal_monotone k ι S₁ h h1) ?_
      refine le_trans (coordinate_ideal_isup_le k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have has_fderiv_at_im_of_has_deriv_at : i < m := lt_of_le_of_lt hi (by omega)
      have exists_square_parameter_configuration := coordinate_map_off_index k ι S S₁ φ T s h
        h_loc_23778 combine_arithmetic_bounds hs hout hnzd h_loc_16353 h_loc_3445 J L m hL i has_fderiv_at_im_of_has_deriv_at
      refine exists_square_parameter_configuration.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem coordinate_map_outside_set [Fintype ι]
    (h_loc_23778 : s ∈ T)
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_loc_16353 : h ∈ T) (h_loc_3445 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iterate_ideal_operation k i J))
    (n : ℕ) (hn : n ≤ m) :
    iterate_ideal_operation k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (iterate_ideal_le_sup_transforms k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : iterate_coordinate_ideal k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    coordinate_change_off_index k ι S S₁ φ T s h
      h_loc_23778 combine_arithmetic_bounds hs hout hnzd h_loc_16353 h_loc_3445 J L m hL l hlm
  refine (monotone_iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (iterate_transform_sup_le k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (iterate_transform_sup_le k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    iterate_ideal_transform_mono_index k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end AnalyticLocalSection

end PolynomialGeometry
end SchemeGeometry_7
