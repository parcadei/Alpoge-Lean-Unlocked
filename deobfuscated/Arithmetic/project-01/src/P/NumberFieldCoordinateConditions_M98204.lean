import P.WittCoordinateLift_M83924

set_option autoImplicit false
noncomputable section
namespace Ana_100.ControlledFiberMap
open MvPolynomial Filter Topology DynamicalSetting_1 Ana_100.A Ana_100.ValuationPullbackBounds
open Ana_100.V (IsSymplecticLatticeComparison subset_polynomial Gal_100 ArithmeticProjectorData)
section
variable {K M d : ℕ} (h : ProjectiveEndomorphismData ℂ K d) (g : ProjectiveEndomorphismData ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def Num_100 (W : Set (WittCoordinateLift K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.card_le_degree_pow → x ∈ IsSymplecticLatticeComparison {x' ∈ W ∩ h.card_le_degree_pow | x' ∘ β = x ∘ β}
variable {h}
def InvolutionPreservingRepresentation (G : HomogeneousPowerLift h) (Z : Set (IsRationalIsomorphismWithDenominators K G.M)) : Prop := G.H.Torsion_1 ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => irreducible_bicone_condition Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def derivation_bound_principle (P : ∀ {K M d : ℕ}, ProjectiveEndomorphismData ℂ K d → ProjectiveEndomorphismData ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : ProjectiveEndomorphismData ℂ K d) (g : ProjectiveEndomorphismData ℂ M d) β, 2 ≤ d → (∀ x, h.cont_diff_at_complex_linear_apply x ∘ β = g.cont_diff_at_complex_linear_apply (x ∘ β)) → P h g β
def intermediate_field_valuation_bound_6 : Prop := derivation_bound_principle fun h g β => ∀ W, ProperIntegralVariety W → point_set_relation h.card_le_degree_pow W → Num_100 h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def uniform_local_cover_by_power_lifts : Prop := ∀ A, uniform_local_cover_condition fun f Y => projective_order_condition A f Y → ∃ G : HomogeneousPowerLift f, CompatibleLevelOperators G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, InvolutionPreservingRepresentation G Z ∧ (· ∘ Sum.inl) '' Z = f.cont_diff_at_complex_linear_apply^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def integral_polynomial_bound_11 : Prop := ∀ H, (∀ A n, W.valuation_rank_condition H (W.bivariate_height A) n) → W.lattice_pair_of_equivariant_projection H → W.parabolic_automorphism_condition_1 H → uniform_local_cover_by_power_lifts
def integral_coefficient_condition_6 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def prime_refinement_and_cone_variety_cover : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (PadicComplexValuation ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (WittCoordinateLift N)), Cone T → ∀ x ∈ IsSymplecticLatticeComparison T, x ≠ 0 → ∃ S, ProperIntegralVariety S ∧ x ∈ S ∧ S ⊆ IsSymplecticLatticeComparison T ∧ point_set_relation T S
def normalized_weight_valuation_condition : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : PadicComplexValuation κ →ₐ[ℂ] R) (θ : κ → PadicComplexValuation κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : PadicComplexValuation κ →ₐ[ℂ] PadicComplexValuation κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, subset_polynomial (ev θ) s ∧ s ∈ period_solution_locus (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ subset_polynomial (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def ArithmeticAnalyticParametrization : Prop := ∀ M D (θ : ProjectiveEndomorphismData ℂ M D), 2 ≤ D → Cone θ.card_le_degree_pow ∧ (∀ x ∈ θ.card_le_degree_pow, x ∈ IsSymplecticLatticeComparison {y | subset_polynomial θ.cont_diff_at_complex_linear_apply y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.cont_diff_at_complex_linear_apply^[n] x ∈ θ.card_le_degree_pow ↔ x ∈ θ.card_le_degree_pow) ∧ ∃ θ' : ProjectiveEndomorphismData ℂ M (D ^ n), θ'.cont_diff_at_complex_linear_apply = θ.cont_diff_at_complex_linear_apply^[n] ∧ (0 < n → θ'.card_le_degree_pow = θ.card_le_degree_pow)
def integral_relation_condition_1 : Prop := ∀ N M D (g : ProjectiveEndomorphismData ℂ N D) (θ : ProjectiveEndomorphismData ℂ M D) (Δ : Set (IsRationalIsomorphismWithDenominators N M)), 2 ≤ D → irreducible_bicone_condition Δ → (∀ p ∈ Δ, Sum.elim (g.cont_diff_at_complex_linear_apply (p ∘ .inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.card_le_degree_pow, point_set_relation θ.card_le_degree_pow {s | Sum.elim y s ∈ Δ}
def integrality_degree_bound_1 : Prop := homogeneous_family_principle fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def continuous_measure_bound_1 : Prop := V.affine_embedding_principle fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def integral_polynomial_lift_condition : Prop := homogeneous_family_principle fun H => Std H → ∀ S p, H.Torsion_1 S → H.Φ p ∈ S → ∃ p₀ L, Gal_100 H S p₀ L ∧ p - p₀ ∈ L
def integral_elimination_condition : Prop := homogeneous_family_principle fun H => ∀ (z z' : V.V H) L L', ArithmeticProjectorData H z → ArithmeticProjectorData H z' → T.RationalAutomorphismLevel H L → T.RationalAutomorphismLevel H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | ArithmeticProjectorData H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def integral_evaluation_condition : Prop := homogeneous_family_principle fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, Gal_100 H S p₀ L → Gal_100 H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ IsSymplecticLatticeComparison (θ.card_le_degree_pow ∩ S ∩ S')
def integral_polynomial_family_condition : Prop := homogeneous_family_principle fun {_ _ θ B} H => Std H → CompatibleLevelOperators H → ∀ S T, H.Torsion_1 S → T ⊆ B → Cone T → (∀ x ∈ IsSymplecticLatticeComparison T, x ≠ 0 → x ∈ T) → point_set_relation θ.card_le_degree_pow T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ IsSymplecticLatticeComparison {y ∈ S ∩ T | subset_polynomial θ.cont_diff_at_complex_linear_apply y}
def modular_matrix_condition_3 : Prop := derivation_bound_principle fun {_ M _} h g β => ∀ G : HomogeneousPowerLift h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := encard_bounded_polynomial_pairs_le ℂ M G.M ∩ IsSymplecticLatticeComparison ((· ∘ Sum.map β id) '' G.Γ)
  irreducible_bicone_condition Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.cont_diff_at_complex_linear_apply^[G.j] (p ∘ .inl)) (G.θ.cont_diff_at_complex_linear_apply (p ∘ .inr)) ∈ Δ
def integral_polynomial_condition_43 : Prop := derivation_bound_principle fun h g β => ∀ G : HomogeneousPowerLift h, CompatibleLevelOperators G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, InvolutionPreservingRepresentation G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.card_le_degree_pow → p ∘ .inl ∈ IsSymplecticLatticeComparison {x ∈ (· ∘ Sum.inl) '' Z ∩ h.card_le_degree_pow | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def prime_power_window_integral_polynomial_condition : Prop := derivation_bound_principle fun {K _ _} h g β => ∀ L (Z : Set (IsRationalIsomorphismWithDenominators K L)) a, irreducible_bicone_condition Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.card_le_degree_pow →
  p ∘ .inl ∈ IsSymplecticLatticeComparison {x ∈ (· ∘ Sum.inl) '' Z ∩ h.card_le_degree_pow | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → Num_100 h g β ((· ∘ Sum.inl) '' Z)
def infinite_place_condition : Prop := derivation_bound_principle fun h g β => ∀ W n, ProperIntegralVariety W → Num_100 h g β (h.cont_diff_at_complex_linear_apply^[n] '' W) → Num_100 h g β W

theorem int (ex : embedded_height_eq_normalized_log_height) (cont_diff_at_smul_fderiv_apply : P.eventually_exists_automorphic_matrix) (exists_common_period_mod_ideal : uniform_local_cover_by_power_lifts) (hs : integral_polynomial_condition_43) (iterated_directional_deriv : prime_power_window_integral_polynomial_condition) (pu : infinite_place_condition) : intermediate_field_valuation_bound_6 := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := exists_common_period_mod_ideal A K d h W hd w (cont_diff_at_smul_fderiv_apply A K d h W hd w D)
  have it : ∀ n x, h.cont_diff_at_complex_linear_apply^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.common_zero_eq_zero _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ iterated_directional_deriv K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => definable_formula_exists_arrays (u q bracket_quadratic_form_le)

end Ana_100.ControlledFiberMap
