import P.FermionicVacuumRelations_M32880
import P.ExistsComplementaryRankMinor_M00397
import P.ExistsPrimitiveResidueMultiple_M97322

set_option autoImplicit false
noncomputable section
namespace Ana_100.ValuationPullbackBounds
open MvPolynomial Filter Topology DynamicalSetting_1 Ana_100.A
open Function (Injective Surjective Bijective)
abbrev WittCoordinateLift (N : ℕ) := Fin (N + 1) → ℂ
abbrev IsRationalIsomorphismWithDenominators (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure HomogeneousPowerLift {N d : ℕ} (f : ProjectiveEndomorphismData ℂ N d) where
  (j M : ℕ)
  θ : ProjectiveEndomorphismData ℂ M (d ^ j)
  B : Set (WittCoordinateLift M)
  H : Homogeneous_1 θ B
  Γ : Set (IsRationalIsomorphismWithDenominators N M)
  hyp : 1 ≤ j ∧ Std H ∧ irreducible_bicone_condition Γ ∧ (∀ p ∈ Γ, Sum.elim (f.cont_diff_at_complex_linear_apply^[j] (p ∘ .inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : ProjectiveEndomorphismData ℂ N d} (G : HomogeneousPowerLift f)
def HomogeneousPowerLift.X : Set (WittCoordinateLift N) := (· ∘ Sum.inl) '' G.Γ
def HomogeneousPowerLift.LocalAutomorphismCompatibility (Y : Set (WittCoordinateLift N)) (Z : Set (IsRationalIsomorphismWithDenominators N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  irreducible_bicone_condition Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.Torsion_1 S ∧ point_set_relation (⋃ k, G.θ.cont_diff_at_complex_linear_apply^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def HomogeneousPowerLift.ScaledLaurentMonomialData (Y : Set (WittCoordinateLift N)) (x : WittCoordinateLift N) : Prop := ∃ (σ : E (dim G.X) → WittCoordinateLift N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ tangent_1 Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def uniform_local_cover_condition (P : ∀ {N d : ℕ}, ProjectiveEndomorphismData ℂ N d → Set (WittCoordinateLift N) → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → P f Y
def homogeneous_lift_local_nonvanishing_cover : Prop := ∀ A, uniform_local_cover_condition fun f Y => projective_order_condition A f Y → ∃ G : HomogeneousPowerLift f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.LocalAutomorphismCompatibility (f.cont_diff_at_complex_linear_apply^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def analytic_polynomial_condition_15 : Prop := ∀ H, (∀ A n, W.valuation_rank_condition H (W.bivariate_height A) n) → W.lattice_pair_of_equivariant_projection H → W.parabolic_automorphism_condition_1 H → homogeneous_lift_local_nonvanishing_cover
def finite_comparison_of_smooth_adjoin : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) k, RelationTerm p k → ∃ w ∉ p, ∀ x ∈ period_solution_locus p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[period_solution_locus p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def witt_lift_analytic_polynomial_condition : Prop := uniform_local_cover_condition fun f Y => (∀ n, ProperIntegralVariety (f.cont_diff_at_complex_linear_apply^[n] '' Y) ∧ dim (f.cont_diff_at_complex_linear_apply^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[n] x) → fderiv ℂ f.cont_diff_at_complex_linear_apply^[n] x '' tangent_1 Y x = tangent_1 (f.cont_diff_at_complex_linear_apply^[n] '' Y) (f.cont_diff_at_complex_linear_apply^[n] x)) ∧
  (∀ Y', ProperIntegralVariety Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, point_set_relation O Y
def analytic_elimination_condition_1 : Prop := uniform_local_cover_condition fun f Y => ∀ x ∈ f.projective_transform_set Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.cont_diff_at_complex_linear_apply^[b + π * k] x = c • f.cont_diff_at_complex_linear_apply^[b] x ∧ fderiv ℂ f.cont_diff_at_complex_linear_apply^[b + π * k] x '' tangent_1 Y x = fderiv ℂ f.cont_diff_at_complex_linear_apply^[b] x '' tangent_1 Y x
def differential_continuity_condition_36 : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) (G : HomogeneousPowerLift f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.LocalAutomorphismCompatibility Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.ScaledLaurentMonomialData Y x
def filtration_integrability_condition_1 : Prop := ∀ N M k (Γ : Set (IsRationalIsomorphismWithDenominators N M)) (γ : ℕ → E k → WittCoordinateLift N) (η : ℕ → E k → WittCoordinateLift M) x, irreducible_bicone_condition Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def number_field_polynomial_height_condition_6 : Prop := uniform_local_cover_condition fun f Y => ∀ (G : HomogeneousPowerLift f) x, x ∈ Y → G.ScaledLaurentMonomialData Y x → x ∈ f.projective_transform_set Y → f.FermionicVacuumRelations Y
def mv_polynomial_elimination_condition : Prop := uniform_local_cover_condition fun f Y => point_set_relation (f.projective_transform_set Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[n] x)) ∧ point_set_relation f.card_le_degree_pow Y ∧
  ∀ n, point_set_relation (f.projective_transform_set (f.cont_diff_at_complex_linear_apply^[n] '' Y)) (f.cont_diff_at_complex_linear_apply^[n] '' Y)
def analytic_polynomial_condition_16 : Prop := uniform_local_cover_condition fun f Y => f.FermionicVacuumRelations Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.cont_diff_at_complex_linear_apply^[n] x)) → point_set_relation (f.projective_transform_set Y) Y
def analytic_polynomial_bound_18 : Prop := homogeneous_family_principle fun {_ _ θ _} H => Std H → ∀ S, H.Torsion_1 S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.FermionicVacuumRelations S
def analytic_independence_condition_1 : Prop := uniform_local_cover_condition fun f Y => ∀ (G : HomogeneousPowerLift f) Z, G.LocalAutomorphismCompatibility Y Z → G.θ.FermionicVacuumRelations ((· ∘ Sum.inr) '' Z) → f.FermionicVacuumRelations Y

theorem homogeneous_circuit_bound {N d n : ℕ} {f : ProjectiveEndomorphismData ℂ N d} {Y} (h : f.FermionicVacuumRelations (f.cont_diff_at_complex_linear_apply^[n] '' Y)) : f.FermionicVacuumRelations Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem polynomial_condition_of_analytic_hypotheses (ex : embedded_height_eq_normalized_log_height) (cont_diff_at_smul_fderiv_apply : P.eventually_exists_automorphic_matrix) (exists_common_period_mod_ideal : homogeneous_lift_local_nonvanishing_cover) (pu : witt_lift_analytic_polynomial_condition) (ch : differential_continuity_condition_36) (en : number_field_polynomial_height_condition_6) (exi_145 : mv_polynomial_elimination_condition) (bilinear_operation_bound : analytic_polynomial_condition_16) : polynomial_relation_condition_107 := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => bilinear_operation_bound N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := exi_145 N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := exists_common_period_mod_ideal A N d f Y hd y (cont_diff_at_smul_fderiv_apply A N d f Y hd y p)
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g symmetric_shear_conjugation
  obtain ⟨w, ⟨u, h_loc_7414, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨homogeneous_circuit_bound (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u h_loc_7414)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem polynomial_elimination_of_transform (ex : embedded_height_eq_normalized_log_height) (cont_diff_at_smul_fderiv_apply : P.eventually_exists_automorphic_matrix) (exists_common_period_mod_ideal : homogeneous_lift_local_nonvanishing_cover) (pu : witt_lift_analytic_polynomial_condition) (sp : analytic_polynomial_bound_18) (transform_polynomial_pair : analytic_independence_condition_1) : polynomial_system_elimination_condition := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := exists_common_period_mod_ideal A N d f Y hd y (cont_diff_at_smul_fderiv_apply A N d f Y hd y p)
  obtain ⟨j, st, bi, valuation_specialization_of_integral_generator, on, mollify_support_and_fderiv⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => homogeneous_circuit_bound (transform_polynomial_pair N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, valuation_specialization_of_integral_generator, on, mollify_support_and_fderiv, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end Ana_100.ValuationPullbackBounds
