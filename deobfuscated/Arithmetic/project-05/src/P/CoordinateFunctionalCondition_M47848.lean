module

public import P.AdjointRelationOfTraceSqEq_M13756
public import P.MapPreservesBilinearForm_M69934

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open MetricCone Had_100 Fin_101

section AdmissibleSubobjectAction
variable {K : Type} [Field K] {N : Fin_101.{0} K} {Γ T : Type}

def auxiliary_analytic_coordinate {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((x i).step (α i))

theorem rank_preserving_hom_transfer {N' : Fin_101.{0} K} (φ : N.toint_102.Hom N'.toint_102)
    (h : ∀ A : N.Sub Unit, eta_100 (M := N') (φ.app Unit A) = eta_100 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (auxiliary_analytic_coordinate t x α) = auxiliary_analytic_coordinate t (fun i => map_mem_cone_of_maps_generators φ h (x i)) α := by
  simp only [auxiliary_analytic_coordinate, map_finite_sup, φ.map_gradient, map_filtration_step_2]

def equivariant_family_condition_1 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    eta_100 (auxiliary_analytic_coordinate t (fun i => x (σ g (a i))) α) = eta_100 (auxiliary_analytic_coordinate t (fun i => x (a i)) α)

theorem exists_step_intertwiner {x : T → N.F} {σ : Γ → T → T} (inv : equivariant_family_condition_1 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.SubspaceDivisorData (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toint_102.Hom N.toint_102, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), eta_100 (M := N) (ψ.app ι A) = eta_100 A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := exists_group_hom_of_mul_on_points N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, Mri_100.zero_step]) (by simp [r, hσ, Mri_100.zero_step]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem exists_equivariant_measure_model [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : equivariant_family_condition_1 x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : Fin_101.{0} K) (φ : M₀.toint_102.Hom N.toint_102)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), eta_100 (M := N) (φ.app ι S) = eta_100 S) (a : AdmissibleSubobjectAction Γ M₀) (x₀ : T → M₀.F),
      M₀.paired_integrals_eq_diagonal = N.paired_integrals_eq_diagonal ∧ (∀ τ, map_mem_cone_of_maps_generators φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.adjoint_sub_eq_smul_imaginary_unit g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.generated_subobject_ratio_multiplier 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => exists_preimage_of_step_mem_range (N.generated_measure_inclusion 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.mem_inclusion_range_iff 𝒰).2 (N.generated_sublattice_mem_divisor_data 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).SubspaceDivisorData (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => generated_subspace_eq_univ <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← map_filtration_step_2 _ (hφ Unit), hx₀]⟩
  have inv₀ : equivariant_family_condition_1 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, rank_preserving_hom_transfer _ (hφ Unit), rank_preserving_hom_transfer _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isometry_cone_map _ (hφ Unit)).injective (by rw [hx₀, ho, Fin_101.cone_map_zero])
  choose ψ hψ hlg using exists_step_intertwiner inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.generated_measure_inclusion 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => Mri_100.ext (funext (hψ g τ))⟩
  · refine measure_bound_of_generators (ψ 1) (ψ := .analytic_at_matrix_of _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, int_102.Hom.identity_hom_apply]
  · refine measure_bound_of_generators (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [int_102.Hom.hom_comp_app, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [int_102.Hom.hom_comp_app, hψ, hψ, hψ, mul]
end AdmissibleSubobjectAction

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := finite_coordinate_space p ⊕ {φ : CommonFormallyEtaleHypersurfaceChart p // etale_chart_condition p φ}

theorem etale_chart_condition_comp_inverse (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : etale_chart_condition p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem etale_chart_smul_iff_1 {c : ZMod p} (hc : c ≠ 0) {φ : CommonFormallyEtaleHypersurfaceChart p} : etale_chart_condition p (c • φ) ↔ etale_chart_condition p φ := by
  simp only [etale_chart_condition, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem coordinate_functional_condition (i : ℕ) : etale_chart_condition p (indexed_coordinate_functional p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [indexed_coordinate_functional, e] using LinearMap.congr_fun h (e p i)
  · simp [indexed_coordinate_functional, e, hn.ne]
theorem etale_chart_add : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by
  refine ⟨fun h => ?_, ((coordinate_functional_condition (p := p) 0).2.and (coordinate_functional_condition (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [indexed_coordinate_functional, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : residue_linear_subgroup p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, etale_chart_condition_comp_inverse g φ.2⟩

structure InvariantLocalRankMap {N : Fin_101.{0} (padic_matrix_set_transform p)} (F : finite_coordinate_space p → N.F) (H : CommonFormallyEtaleHypersurfaceChart p → N.F) : Prop where
  map_eq_zero_of_condition : F 0 = 0
  inv : equivariant_family_condition_1 (Sum.elim F fun φ => H φ.1) Tag.move
  map_smul_of_ne_zero : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_smul : ∀ (c : ZMod p) φ, c ≠ 0 → etale_chart_condition p φ → H (c • φ) = H φ
  mean : (F (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0
  adj_100 : Mri_100.compatible_ring_filtrations (F (e p 0)) (H (indexed_coordinate_functional p 0))
  residue_eq : matrix_family_bilinear_form (F (e p 0)) (F (e p 1)) = 0
  prime_measure_compatibility : matrix_family_bilinear_form (F (e p 0)) (H (indexed_coordinate_functional p 1)) = 0
  residue_identity : matrix_family_bilinear_form (H (indexed_coordinate_functional p 0)) (H (indexed_coordinate_functional p 1)) = 0
  add_independent_shear_invariant : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  index_injectivity : H (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊞₂ H (indexed_coordinate_functional p 1) = H (indexed_coordinate_functional p 0) ⊞₂ H (indexed_coordinate_functional p 1)

open Classical in
theorem InvariantLocalRankMap.scaled_sum_eq_interval_integral {N : Fin_101.{0} (padic_matrix_set_transform p)} (hN : N.paired_integrals_eq_diagonal = 1) {F : finite_coordinate_space p → N.F} {H : CommonFormallyEtaleHypersurfaceChart p → N.F}
    (h : InvariantLocalRankMap F H) : ∃ Z : NormalizedActionData p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, etale_chart_condition p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := exists_equivariant_measure_model (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.map_eq_zero_of_condition
  let H₀ : CommonFormallyEtaleHypersurfaceChart p → M₀.F := fun φ => if hφ : etale_chart_condition p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have h_loc_20516 : ∀ {φ} (hφ : etale_chart_condition p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, map_mem_cone_of_maps_generators ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, etale_chart_condition p φ → map_mem_cone_of_maps_generators ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [h_loc_20516 hφ, hx]; rfl
  have inj := (isometry_cone_map ι (hι Unit)).injective
  have e₀ := coordinate_functional_condition (p := p) 0
  have e₁ := coordinate_functional_condition (p := p) 1
  let X : EquivariantVectorCovectorFamily a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      equivariant_on_nonzero := fun g d _ => move g _
      dual_equivariant := fun g φ hφ => by rw [h_loc_20516 hφ, h_loc_20516 (etale_chart_condition_comp_inverse g hφ), move]; rfl
      map_smul_of_ne_zero := fun c d hc => inj (by rw [hF, hF, h.map_smul_of_ne_zero c d hc])
      h_smul := fun c φ hc => by
        by_cases hφ : etale_chart_condition p φ
        · exact inj (by rw [hH hφ, hH ((etale_chart_smul_iff_1 hc).2 hφ), h.h_smul c φ hc hφ])
        · simp only [H₀, etale_chart_smul_iff_1 hc, hφ, dite_false]
      mean := by rw [← Fin_101.cone_map_preserves_coordinate ι (hι Unit), hF, h.mean]
      adj_100 := by rw [← compatible_pair_map_iff_1 ι (hι Unit), hF, hH e₀]; exact h.adj_100
      residue_eq := by rw [← Fin_101.map_preserves_bilinear_form_1 ι (hι Unit), hF, hF, h.residue_eq]
      prime_measure_compatibility := by rw [← Fin_101.map_preserves_bilinear_form_1 ι (hι Unit), hF, hH e₁, h.prime_measure_compatibility]
      residue_identity := by rw [← Fin_101.map_preserves_bilinear_form_1 ι (hι Unit), hH e₀, hH e₁, h.residue_identity]
      add_independent_shear_invariant := inj (by simp only [Fin_101.map_binary_sum, hF, h.add_independent_shear_invariant])
      index_injectivity := inj (by simp only [Fin_101.map_binary_sum, hH e₀, hH e₁, hH etale_chart_add, h.index_injectivity]) }
  obtain ⟨B⟩ := Ari_102.PrimeLocalAnalysis.scaled_sum_eq_interval_integral (mass.trans hN) X
  let Z : NormalizedActionData p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.valuation_matrix_projection_eq hd).trans (hF d), fun φ hφ => (Z.height_eq_chart_value hφ).trans (hH hφ)⟩

end Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
