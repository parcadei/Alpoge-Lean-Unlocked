import P.IsUnitIffFinitePlaceEqOne_M85660

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace ResidueFieldSpecialization
variable (D : ResidueFieldSpecialization F K g)

def ring (ψ : K) : Subring K := (integralClosure (Algebra.adjoin D.O {ψ}) K).toSubring

theorem mem_of_valuation_tests {ψ f : K} : f ∈ D.ring ψ ↔ IsIntegral (Algebra.adjoin D.O {ψ}) f := Iff.rfl

theorem generators_mem_ring (ψ : K) : ψ ∈ D.ring ψ ∧ ∀ a : D.O, algebraMap F K a ∈ D.ring ψ :=
  ⟨isIntegral_algebraMap (x := (⟨ψ, Algebra.self_mem_adjoin_singleton _ _⟩ : Algebra.adjoin D.O {ψ})),
    fun a => isIntegral_algebraMap (x := algebraMap D.O (Algebra.adjoin D.O {ψ}) a)⟩

theorem ring_le_of_generators_mem {ψ : K} (P : ValuationSubring K) (hψ : ψ ∈ P) (hO : ∀ a : D.O, algebraMap F K a ∈ P) {f : K}
    (hf : f ∈ D.ring ψ) : f ∈ P := by
  have h : ∀ x ∈ Algebra.adjoin D.O {ψ}, x ∈ P := fun x hx => Algebra.adjoin_induction (by simpa) hO
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((D.mem_of_valuation_tests.1 hf).map_of_comp_eq (T := P)
    ((Algebra.adjoin D.O {ψ}).val.toRingHom.codRestrict P fun x => h x x.2) (RingHom.id K) rfl)
  exact y.2

def exists_adjoin_lift : D.ring D.φ.1 →+* D.V :=
  (D.ring D.φ.1).subtype.codRestrict D.V fun f => D.ring_le_of_generators_mem D.V D.φ.2 (fun a => (D.const a).2) f.2

@[simp] theorem coe_adjoin_lift (f : D.ring D.φ.1) : (D.exists_adjoin_lift f : K) = f := rfl

def dist_le_of_rare_residue_error : D.ring D.φ.1 →+* D.L := D.ρ.comp D.exists_adjoin_lift

theorem noetherian_of_normalized_gap_basis (weierstrass_invariants_and_torsion_mem : Regular_1) : IsNoetherianRing (D.ring D.φ.1) := by
  have : Algebra.FiniteType D.O (Algebra.adjoin D.O {D.φ.1}) := .adjoin_of_finite (Set.finite_singleton _)
  have := Algebra.FiniteType.isNoetherianRing D.O (Algebra.adjoin D.O {D.φ.1})
  have := ((weierstrass_invariants_and_torsion_mem F K g D).2.2.2 D.φ.1 (by simp)).1
  exact IsNoetherianRing.of_finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K)

theorem exists_factor_of_residue_zero (cl : field_extension_type) (weierstrass_invariants_and_torsion_mem : Regular_1) (y : K) :
    ∃ a ∈ D.ring D.φ.1, ∃ b ∈ D.ring D.φ.1, b ≠ 0 ∧ y = a / b := by
  have clear {f : K} (hf : IsIntegral (Algebra.adjoin F {D.φ.1}) f) :
      ∃ e : D.O, algebraMap F K e ≠ 0 ∧ algebraMap F K e * f ∈ D.ring D.φ.1 := by
    obtain ⟨a, ha⟩ := (weierstrass_invariants_and_torsion_mem F K g D).2.2.1 f
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := D.O) a
    have h0 : (q : F) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hq
    refine ⟨q, (map_ne_zero _).2 h0, (((weierstrass_invariants_and_torsion_mem F K g D).2.2.2 D.φ.1 (by simp)).2 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
      .mul (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) q)) hf⟩⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, show q * (algebraMap D.O F p / algebraMap D.O F q) = p from
      mul_div_cancel₀ _ h0]
    exact (D.V.valuation_le_one_iff _).2 (D.const p).2
  obtain ⟨c, hc, h0, hy⟩ := (cl F K _ D.transcendental_and_finite_dimensional_1.1 D.transcendental_and_finite_dimensional_1.2).2.2.1 y
  obtain ⟨d, hd, hdc⟩ := clear (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {D.φ.1})))
  obtain ⟨e, he, h_loc_17223⟩ := clear hy
  refine ⟨_, mul_mem ((D.generators_mem_ring _).2 d) h_loc_17223, _, mul_mem ((D.generators_mem_ring _).2 e) hdc,
    mul_ne_zero he (mul_ne_zero hd h0), ?_⟩
  change y = _ / (_ * (_ * c))
  field_simp

theorem exists_fraction_representation_1 (cl : field_extension_type) (weierstrass_invariants_and_torsion_mem : Regular_1) (on : matrix_row_condition) :
    IsDedekindDomain D.dist_le_of_rare_residue_error.range ∧ ∀ y : D.L, ∃ a b, D.dist_le_of_rare_residue_error b ≠ 0 ∧ y = D.dist_le_of_rare_residue_error a / D.dist_le_of_rare_residue_error b := by
  have := (weierstrass_invariants_and_torsion_mem F K g D).1
  obtain ⟨-, hD, hc, -⟩ := cl D.κ D.L _ D.transcendental_and_finite_dimensional.1 D.transcendental_and_finite_dimensional.2
  have h (y : D.L) : y ∈ D.dist_le_of_rare_residue_error.range ↔ IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y :=
    ⟨fun ⟨f, hf⟩ => (on F K g D y).2 ⟨D.exists_adjoin_lift f, f.2, hf⟩, fun hy =>
      have ⟨f, hf, e⟩ := (on F K g D y).1 hy; ⟨⟨f, hf⟩, e⟩⟩
  refine ⟨?_, fun y => ?_⟩
  · rw [show D.dist_le_of_rare_residue_error.range = (integralClosure (Algebra.adjoin D.κ {D.ρ D.φ}) D.L).toSubring from Subring.ext h]
    exact hD
  · obtain ⟨c, hc, h0, hy⟩ := hc y
    obtain ⟨a, ha⟩ := (h _).2 hy
    obtain ⟨b, rfl⟩ := (h c).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin D.κ {D.ρ D.φ})))
    exact ⟨a, b, h0, by rw [ha, mul_div_cancel_left₀ _ h0]⟩

theorem ker_reduction_eq_span_uniformizer (weierstrass_invariants_and_torsion_mem : Regular_1) {π : D.O} (hπ : Irreducible π) :
    RingHom.ker D.dist_le_of_rare_residue_error = Ideal.span {⟨algebraMap F K π, (D.generators_mem_ring _).2 π⟩} := by
  have hk (a : D.O) : D.ρ (D.const a) = 0 ↔ π ∣ a := by
    rw [← D.residue_const_eq, map_eq_zero, ← not_ne_iff, map_ne_zero_iff_is_unit D.residue_map_surjective_1, ← Ideal.mem_span_singleton,
      ← hπ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine le_antisymm (fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((hk π).2 dvd_rfl))
  obtain ⟨-, h1, h2, h3⟩ := weierstrass_invariants_and_torsion_mem F K g D
  have h3 := (h3 D.φ.1 (by simp)).2
  have hf := (h1 (D.exists_adjoin_lift f)).1 hf
  obtain ⟨a, ha⟩ := h2 f
  rw [coe_adjoin_lift, ha] at hf
  have h_mem_745 := (D.algebra_map_mem_of_abs_le_one a).1 ((D.V.valuation_le_one_iff _).1 hf.le)
  obtain ⟨b, hb⟩ := (hk ⟨a, h_mem_745⟩).1 ((h1 _).2 hf)
  obtain rfl : a = π * b := congrArg Subtype.val hb
  have h0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  refine Ideal.mem_span_singleton'.2 ⟨⟨f * algebraMap F K (π : F)⁻¹, (h3 _).2 ⟨(D.V.valuation_le_one_iff _).1 ?_,
    .mul ((h3 _).1 f.2).2 (isIntegral_algebraMap (x := algebraMap F (Algebra.adjoin F {D.φ.1}) _))⟩⟩,
    Subtype.ext (by simp [h0])⟩
  rw [map_mul, ha, ← map_mul, ← map_mul, mul_comm (π : F), mul_inv_cancel_right₀ h0]
  exact (D.V.valuation_le_one_iff _).2 (D.const b).2

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
