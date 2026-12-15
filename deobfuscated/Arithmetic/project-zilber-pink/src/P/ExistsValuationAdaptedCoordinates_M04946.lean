import P.ProjectiveGeneratorsTrdegBound_M34195

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.differential_field_condition_11
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open valuation_matrix_subring (BoundedMatrixComparison rational_matrix_algebra_extension_condition OrderedFamilyIso PeriodGrowthBounds PeriodIsogenyData matrix_relation_combine parabolic_conjugation_integrality exists_subst_hom_preserving_constant cocharacter_continuation_condition)
section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {N n : ℕ} (ψ : B →+* B')
theorem map_sum_smul_matrix {ι : Type} [Fintype ι] (x : ι → B) (c : ι → transform_compatible N B) : (∑ i, x i • c i).map ψ = ∑ i, ψ (x i) • (c i).map ψ := by
  ext a b; simp [Matrix.sum_apply]
theorem map_matrix_ad (L : IntegralLieBracket N) (x : complex_coordinate_condition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext a b; simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 (g : transform_compatible N B) (x : complex_coordinate_condition N B) : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := funext fun i => ψ.map_mulVec g x i
theorem combine_sum_smul {ι : Type} [Fintype ι] (c : Fin N → transform_compatible N B) (z : ι → B) (x : ι → complex_coordinate_condition N B) :
    matrix_relation_combine c (∑ j, z j • x j) = ∑ j, z j • matrix_relation_combine c (x j) := by
  simp only [matrix_relation_combine, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
  exact Finset.sum_comm
theorem matrix_relation_change_basis {c c' : Fin N → transform_compatible N B} {g : transform_compatible N B} (h : ∀ x, g * matrix_relation_combine c x = matrix_relation_combine c' (g *ᵥ x) * g) (x : complex_coordinate_condition N B') :
    g.map ψ * matrix_relation_combine (fun i => (c i).map ψ) x = matrix_relation_combine (fun i => (c' i).map ψ) (g.map ψ *ᵥ x) * g.map ψ := by
  rw [show x = ∑ j, x j • ψ ∘ Pi.single j 1 by ext i; simp [Pi.single_apply, apply_ite ψ], mulVec_sum]
  simp only [mulVec_smul, combine_sum_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_matrix_mul_vec_1]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (·.map ψ) (h (Pi.single j 1))
  simp only [Matrix.map_mul, matrix_relation_combine, map_sum_smul_matrix] at this
  exact this
theorem signed_level_set_estimate (d : Derivation ℤ B' B') : ArithmeticCompatibility ψ (d.toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) := fun a b =>
  (congrArg d (map_mul ψ a b)).trans ((d.leibniz _ _).trans (congrArg _ (mul_comm _ _)))
theorem uniform_matrix_estimate_of_arithmetic [IsDomain B] [CharZero B] (d : Derivation ℤ B B) {r : B} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨f, z, e⟩ := h
  induction k : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  have o : f.natDegree ≠ 0 := fun o => z (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero o] at e ⊢
    rw [show f.coeff 0 = 0 by simpa using e, map_zero])
  have := d.comp_aeval_eq r f
  rw [e, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.elim (fun w => ih _ (k ▸ Polynomial.natDegree_derivative_lt o) _
    (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero o) w rfl) id
variable {s : ValuativeRankOneBounds} {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g : transform_compatible s.N B}
include ψ in
theorem period_isogeny_map_1 (h : PeriodIsogenyData s B) : PeriodIsogenyData s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  rw [show scaled_mul_mem_filtration s.L B' = ψ.mapMatrix (scaled_mul_mem_filtration s.L B) from Matrix.ext fun _ _ => (map_intCast ψ _).symm, ← RingHom.map_det]
  exact h.2.map ψ⟩
theorem integral_extension_map_1 (h : rational_matrix_algebra_extension_condition P φ g) : rational_matrix_algebra_extension_condition P (ψ.comp φ) (g.map ψ) := by
  refine ⟨h.1.map ψ.mapMatrix, fun x => (matrix_relation_change_basis ψ h.2.1 x).trans (congrArg (fun c => matrix_relation_combine c _ * _) (funext fun i =>
    Matrix.ext fun _ _ => map_intCast ψ _)), ?_⟩
  have := congrArg (·.map ψ) h.2.2
  simp only [Matrix.map_mul, BoundedMatrixComparison.ad, matrix_relation_combine, map_sum_smul_matrix, parabolic_conjugation_integrality, diagonal_map (map_zero ψ), map_sub, map_natCast, map_one] at this
  exact this
theorem ordered_family_iso_map {𝒬} (h : OrderedFamilyIso P 𝒬 φ g) : OrderedFamilyIso P 𝒬 (ψ.comp φ) (g.map ψ) := ⟨integral_extension_map_1 ψ h.1, fun Q m => by
  rw [← MvPolynomial.map_map, ← h.2 Q m, exists_subst_hom_preserving_constant, exists_subst_hom_preserving_constant, MvPolynomial.eval₂_comp_left]
  exact congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext_int _ _) (funext fun i => by simp [mulVec, dotProduct])⟩
theorem exists_computable_bound (de : coordinate_ratio_analyticity_and_matrix_ode) (e : BoundedThetaHom P.t) (o : P.AffineRelationSystem) (d : Derivation ℤ B B) : P.val_166 φ d :=
  ((de _ _ _ e).2 P.d fun i j => (o.dt i j).1).2 _ φ _ (signed_level_set_estimate φ d)
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N p M : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {v : PadicComplexValuation p} {R : Type} [CommRing R]
  (δ : W.ModularDivisibilityData v M R)
structure AnalyticParametrization (d : Fin s.m → Derivation ℤ R R) (a : Fin s.m → complex_coordinate_condition s.N R) : Prop where
  du : IsTraceDualFrame d (δ.φ ∘ (W.P δ.j).t) ∧ ∀ i j r, d i (d j r) = d j (d i r)
  ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, ArithmeticCompatibility ψ e → (∀ r, e r = ∑ j, e (δ.φ ((W.P δ.j).t j)) * ψ (d j r)) ∧
    δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) • ((W.P δ.j).Γ j).map (ψ.comp δ.φ) =
      ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ
  cn : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e b, PeriodGrowthBounds (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e b ↔
    b = ∑ j, e (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j
theorem exists_valuation_adapted_coordinates (de : coordinate_ratio_analyticity_and_matrix_ode) (co : cocharacter_continuation_condition) (A : W.LocalArithmeticCompatibility H N) : ∃ d a, AnalyticParametrization δ d a := by
  obtain ⟨e, o, u, -⟩ := A.exists_unique_adic_variable_lift δ.j
  obtain ⟨⟨d, h⟩, k⟩ := de _ _ _ δ.transfer_invariant_valuation_predicate.1
  choose a ha _ using fun j => (co s _ _ _ δ.φ o (period_isogeny_map_1 δ.φ u) _ δ.iso.1).1 (d j) (exists_computable_bound de e o (d j))
  have ch : ∀ {B : Type} [CommRing B] (ψ : R →+* B) e, ArithmeticCompatibility ψ e → δ.g.map e + δ.g.map ψ * ∑ j, e (δ.φ ((W.P δ.j).t j)) •
      ((W.P δ.j).Γ j).map (ψ.comp δ.φ) = ad s.L B (∑ j, e (δ.φ ((W.P δ.j).t j)) • ψ ∘ a j) * δ.g.map ψ := fun ψ e b => by
    rw [show δ.g.map e = ∑ j, e (δ.φ ((W.P δ.j).t j)) • (δ.g.map (d j)).map ψ from Matrix.ext fun x y =>
      ((Matrix.sum_apply _ _ _ _).trans ((k d h).2 _ ψ e b _).symm).symm]
    refine Eq.trans ?_ (congrArg (· * δ.g.map ψ) (combine_sum_smul (fun i => (s.L.c i).map Int.cast) _ fun j => ψ ∘ a j).symm)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map ψ) (ha j).2
    simp only [BoundedMatrixComparison.estimate_of_single_depth_weight, show ∀ i, d j (δ.φ _) = _ from h j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_mul, Matrix.map_add _ (map_add ψ), map_matrix_ad] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  exact ⟨d, a, ⟨h, (k d h).1⟩, fun ψ e b => ⟨(k d h).2 _ ψ e b, ch ψ e b⟩, fun ψ e' b =>
    have c : PeriodGrowthBounds (W.P δ.j) (ψ.comp δ.φ) (δ.g.map ψ) e' (∑ j, e' (ψ (δ.φ ((W.P δ.j).t j))) • ψ ∘ a j) := ⟨exists_computable_bound de e o e', ch ψ _ (signed_level_set_estimate ψ e')⟩
    ⟨fun w => ((co s _ _ _ (ψ.comp δ.φ) o (period_isogeny_map_1 (ψ.comp δ.φ) u) _ (integral_extension_map_1 ψ δ.iso.1)).1 e' c.1).unique w c, fun w => w ▸ c⟩⟩
variable {δ} {d : Fin s.m → Derivation ℤ R R} {a₀ : Fin s.m → complex_coordinate_condition s.N R}
theorem AnalyticParametrization.is_unit_of_invertible_change [Fact p.Prime] (b : AnalyticParametrization δ d a₀) {a : AnalyticLocalSection v C s M} {ι : R →+* a.R} (h : BaseChangeCompatibility a δ ι) (i : Fin s.m) :
    a.A i = ι ∘ a₀ i ∧ ∀ r, a.d i (ι r) = ι (d i r) := by
  have e : ∀ j, a.d i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun j => (h.t j).1 ▸ a.dt i j
  exact ⟨((b.cn ι _ _).1 (h.t i).2).trans (by simp only [e]; simp), fun r => ((b.ch ι _ (signed_level_set_estimate ι (a.d i))).1 r).trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j)).trans (by simp))⟩
theorem ModularDivisibilityData.exists_unique_adic_variable_lift (specialize_integer_variables : specialization_differential_valuation) (A : W.LocalArithmeticCompatibility H N) (δ : W.ModularDivisibilityData v M R) : δ.φ.Etale ∧ δ.lam.Etale ∧
    BoundedThetaHom (Subring.inclusion δ.mul_mem_both.le ∘ (W.P δ.j).t) :=
  have k := (specialize_integer_variables _ _ _ (A.exists_unique_adic_variable_lift δ.j).1).2.2.2.1
  have e := (k _ _).1.2 δ.mul_mem_both.exists_unique_adic_variable_lift
  ⟨(k _ _).1.1 δ.transfer_invariant_valuation_predicate.1, ((specialize_integer_variables _ _ _ e).2.2.2.1 _ _).1.1 δ.transfer_invariant_valuation_predicate.1, e⟩

end finite_scale_index.extended_lie_algebra.differential_field_condition_11
