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

def auxiliary_analytic_coordinate {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) ((x i).step (α i))

theorem rank_preserving_hom_transfer {N' : Fin_101.{0} K} (φ : N.toint_102.Hom N'.toint_102)
    (h : ∀ A : N.Sub Unit, eta_100 (M := N') (φ.app Unit A) = eta_100 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (auxiliary_analytic_coordinate t x α) = auxiliary_analytic_coordinate t (fun i => map_mem_cone_of_maps_generators φ h (x i)) α := by
  simp only [auxiliary_analytic_coordinate, Fin_101.map_finite_sup, int_102.Hom.map_gradient, Fin_101.map_filtration_step_2]
def equivariant_family_condition_1 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    eta_100 (auxiliary_analytic_coordinate t (fun i => x (σ g (a i))) α) = eta_100 (auxiliary_analytic_coordinate t (fun i => x (a i)) α)

private theorem exists_atlas_with_reduced_depth {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, Mri_100.zero_step]
  | some q => rfl

theorem exists_step_intertwiner {x : T → N.F} {σ : Γ → T → T} (inv : equivariant_family_condition_1 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.SubspaceDivisorData (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toint_102.Hom N.toint_102, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), eta_100 (M := N) (ψ.app ι A) = eta_100 A := by
  refine (Fin_101.exists_group_hom_of_mul_on_points N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (Fin_101.SubspaceDivisorData.mono
      (Set.range_subset_iff.2 fun q => Fin_101.mem_divisor_data_of_generated (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [exists_atlas_with_reduced_depth ho, exists_atlas_with_reduced_depth (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem exists_equivariant_measure_model [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : equivariant_family_condition_1 x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : Fin_101.{0} K) (φ : M₀.toint_102.Hom N.toint_102)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), eta_100 (M := N) (φ.app ι S) = eta_100 S)
      (a : AdmissibleSubobjectAction Γ M₀) (x₀ : T → M₀.F),
      M₀.paired_integrals_eq_diagonal = N.paired_integrals_eq_diagonal ∧ (∀ τ, map_mem_cone_of_maps_generators φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.adjoint_sub_eq_smul_imaginary_unit g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (map_mem_cone_of_maps_generators (N.generated_measure_inclusion 𝒰) (measure_preserving_ultrafilter_map Unit)) := fun τ => by
    rw [Fin_101.range_eq_stepwise_divisor_data]
    exact fun α => Fin_101.mem_divisor_data_of_generated (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : equivariant_family_condition_1 x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← measure_preserving_ultrafilter_map κ, ← measure_preserving_ultrafilter_map κ,
      rank_preserving_hom_transfer _ (measure_preserving_ultrafilter_map Unit), rank_preserving_hom_transfer _ (measure_preserving_ultrafilter_map Unit)]
    simpa only [hx₀] using inv g t b α
  have h_loc_17766 : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).SubspaceDivisorData (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    Fin_101.generated_subspace_eq_univ (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (Mri_100.step · q.2) (hx₀ q.1)⟩)
  have h_ne_zero_819 : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (Fin_101.isometry_cone_map _ _).injective (by rw [hx₀, ho, Fin_101.cone_map_zero])
  have h_loc_21922 : x₀ o = 0 := by simpa only [one] using h_ne_zero_819 1
  choose ψ hψ the_104 using fun g => exists_step_intertwiner inv₀ h_loc_21922 h_ne_zero_819 h_loc_17766 g
  have bounded_field_representation_one : ψ 1 = int_102.Hom.analytic_at_matrix_of _ := Fin_101.measure_preserving_ext_on_family h_loc_17766 (the_104 1) (Fin_101.is_measure_preserving.analytic_at_matrix_of _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, int_102.Hom.identity_hom_apply])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    Fin_101.measure_preserving_ext_on_family h_loc_17766 (the_104 _) (Fin_101.is_measure_preserving.comp (the_104 h) (the_104 g))
      (Set.forall_mem_range.2 fun q => by simp only [int_102.Hom.hom_comp_app, hψ, mul])
  exact ⟨N.gen 𝒰, N.generated_measure_inclusion 𝒰, measure_preserving_ultrafilter_map,
    ⟨⟨ψ, fun _ _ _ => by rw [bounded_field_representation_one, int_102.Hom.identity_hom_apply], fun _ _ _ _ _ => by rw [hmul, int_102.Hom.hom_comp_app]⟩,
      the_104⟩, x₀, measure_preserving_ultrafilter_map.paired_integrals_eq_diagonal.symm, hx₀,
    fun g τ => Mri_100.ext (funext fun α => hψ g τ α)⟩
end AdmissibleSubobjectAction

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := finite_coordinate_space p ⊕ {φ : CommonFormallyEtaleHypersurfaceChart p // etale_chart_condition p φ}

theorem etale_chart_condition_comp_inverse (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) :
    etale_chart_condition p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem etale_chart_smul_iff_1 {c : ZMod p} (hc : c ≠ 0) {φ : CommonFormallyEtaleHypersurfaceChart p} :
    etale_chart_condition p (c • φ) ↔ etale_chart_condition p φ := by
  simp [etale_chart_condition, hc]
theorem coordinate_functional_condition (i : ℕ) : etale_chart_condition p (indexed_coordinate_functional p i) := by
  refine ⟨fun h => by simpa [indexed_coordinate_functional, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [indexed_coordinate_functional, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem etale_chart_add : etale_chart_condition p (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := by
  refine ⟨fun h => by simpa [indexed_coordinate_functional, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [indexed_coordinate_functional, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : residue_linear_subgroup p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, etale_chart_condition_comp_inverse g φ.2⟩

private theorem move_one (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : residue_linear_subgroup p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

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
theorem InvariantLocalRankMap.scaled_sum_eq_interval_integral {N : Fin_101.{0} (padic_matrix_set_transform p)} (hN : N.paired_integrals_eq_diagonal = 1) {F : finite_coordinate_space p → N.F}
    {H : CommonFormallyEtaleHypersurfaceChart p → N.F} (h : InvariantLocalRankMap F H) :
    ∃ Z : NormalizedActionData p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, etale_chart_condition p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @exists_equivariant_measure_model (padic_matrix_set_transform p) _ N (residue_linear_subgroup p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      move_one move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.map_eq_zero_of_condition]
  have inj := (Fin_101.isometry_cone_map j (hj Unit)).injective
  have I : ∀ τ τ', matrix_family_bilinear_form (x₀ τ) (x₀ τ') =
      matrix_family_bilinear_form (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← Fin_101.map_preserves_bilinear_form_1 j (hj Unit), hx, hx]
  let X : EquivariantVectorCovectorFamily a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : etale_chart_condition p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      equivariant_on_nonzero := fun g d _ => ha g (.inl d)
      dual_equivariant := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (etale_chart_condition_comp_inverse g hψ)]; exact ha g _
      map_smul_of_ne_zero := fun c d hc => inj (by rw [hx, hx]; exact h.map_smul_of_ne_zero c d hc)
      h_smul := fun c ψ hc => by
        by_cases hψ : etale_chart_condition p ψ
        · simp only [dif_pos hψ, dif_pos ((etale_chart_smul_iff_1 hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.h_smul c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (etale_chart_smul_iff_1 hc).1 hψ)]
      mean := by rw [← Fin_101.cone_map_preserves_coordinate j (hj Unit), hx]; exact h.mean
      adj_100 := by
        simp only [dif_pos (coordinate_functional_condition 0)]
        rw [← Fin_101.compatible_pair_map_iff_1 j (hj Unit), hx, hx]; exact h.adj_100
      residue_eq := (I _ _).trans h.residue_eq
      prime_measure_compatibility := by simp only [dif_pos (coordinate_functional_condition 1)]; exact (I _ _).trans h.prime_measure_compatibility
      residue_identity := by
        simp only [dif_pos (coordinate_functional_condition 0), dif_pos (coordinate_functional_condition 1)]
        exact (I _ _).trans h.residue_identity
      add_independent_shear_invariant := inj (by simp only [Fin_101.map_binary_sum, hx]; exact h.add_independent_shear_invariant)
      index_injectivity := by
        simp only [dif_pos etale_chart_add, dif_pos (coordinate_functional_condition 0), dif_pos (coordinate_functional_condition 1)]
        exact inj (by simp only [Fin_101.map_binary_sum, hx]; exact h.index_injectivity) }
  have hm₀ : M₀.paired_integrals_eq_diagonal = 1 := hm.trans hN
  obtain ⟨B⟩ := PrimeLocalAnalysis.scaled_sum_eq_interval_integral hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (NormalizedActionData.valuation_matrix_projection_eq _ hd).trans (hx (.inl d)),
    fun ψ hψ => (NormalizedActionData.height_eq_chart_value _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
