import P.IsUnitIffFinitePlaceEqOne_M85660
import P.OrderAlgebraMapEqZero_M26786

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace ResidueFieldSpecialization
variable (D : ResidueFieldSpecialization F K g)

def weighted_moment_condition (j : K →ₐ[F] F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) : Prop :=
  ∀ f : D.V, regular_at_laurent_place j f.1 → regular_at_laurent_place j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

variable {D} {j : K →ₐ[F] F⸨X⸩} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩}

variable (D) in
private theorem exists_normalized_smul_1 (weierstrass_invariants_and_torsion_mem : Regular_1) {f : K} (hf : regular_at_laurent_place j f) (h0 : f ≠ 0) :
    ∃ a ≠ (0 : F), ∃ h : D.V, h.1 = a • f ∧ D.V.valuation h.1 = 1 ∧ regular_at_laurent_place j h.1 := by
  obtain ⟨a, ha⟩ := (weierstrass_invariants_and_torsion_mem F K g D).2.2.1 f
  have wed_100 : D.V.valuation f ≠ 0 := (map_ne_zero _).2 h0
  have h1 : D.V.valuation (a⁻¹ • f) = 1 := by
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ wed_100]
  refine ⟨a⁻¹, inv_ne_zero (by rintro rfl; simp [ha] at wed_100), ⟨_, (D.V.valuation_le_one_iff _).1 h1.le⟩, rfl, h1,
    fun P hP h => ?_⟩
  change a⁻¹ • f ∈ P
  rw [Algebra.smul_def]
  exact P.mul_mem _ _ (hP _) (hf P hP h)

theorem weighted_moment_condition.exists_nonzero_smul_of_common_image (hE : D.weighted_moment_condition j Φ τ j') (weierstrass_invariants_and_torsion_mem : Regular_1) {f : K} (hf : regular_at_laurent_place j f) :
    ∃ a ≠ (0 : F), BoundedFiltration (algebraMap D.O F).range (a • Φ (j f)) := by
  obtain rfl | h0 := eq_or_ne f 0
  · exact ⟨1, one_ne_zero, fun n => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, h, e, -, hh⟩ := exists_normalized_smul_1 D weierstrass_invariants_and_torsion_mem hf h0
  obtain ⟨-, y, hy, -⟩ := hE h hh
  refine ⟨a, ha, fun n => ⟨y.coeff n, ?_⟩⟩
  rw [← series_equiv_map_smul, ← laurent_embedding_smul, ← e, ← hy]
  rfl

theorem weighted_moment_condition.tensor_map_of_pure_tensor_formula (hE : D.weighted_moment_condition j Φ τ j') (weierstrass_invariants_and_torsion_mem : Regular_1) (hτ : Function.Surjective τ) {f : K} (hf : regular_at_laurent_place j f)
    {y : D.O⸨X⸩} (hy : y.map D.O.subtype = Φ (j f)) : y.map τ ∈ regular_away_from_pole_algebra j' := by
  by_cases hV : f ∈ D.V
  · obtain ⟨h1, z, hz, e⟩ := hE ⟨f, hV⟩ hf
    obtain rfl : y = z := HahnSeries.ext (funext fun n =>
      Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) (hy.trans hz.symm)))
    exact e ▸ Algebra.subset_adjoin ⟨_, h1, rfl⟩
  obtain ⟨a, ha, h, e, h1, hh⟩ := exists_normalized_smul_1 D weierstrass_invariants_and_torsion_mem hf (by rintro rfl; exact hV D.V.zero_mem)
  have hn : a⁻¹ ∉ D.O := fun H => hV <| by
    have := D.V.mul_mem _ _ ((D.algebra_map_mem_of_abs_le_one _).2 H) h.2
    rwa [e, ← Algebra.smul_def, inv_smul_smul₀ ha] at this
  have h_mem_745 : a ∈ D.O := (D.algebra_map_mem_of_abs_le_one a).1 <| (D.V.mem_or_inv_mem _).resolve_right fun H =>
    hn ((D.algebra_map_mem_of_abs_le_one _).1 (by rwa [map_inv₀]))
  have h_loc_878 : τ ⟨a, h_mem_745⟩ = 0 := by_contra fun H => by
    obtain ⟨b, hb⟩ := ((map_ne_zero_iff_is_unit hτ _).1 H).exists_right_inv
    exact hn (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb) ▸ b.2)
  obtain ⟨-, z, hz, e'⟩ := hE h hh
  rw [e, laurent_embedding_smul, series_equiv_map_smul, ← hy] at hz
  refine absurd ((D.residue_zero_iff_valuation_small h).1 ((map_eq_zero j').1 (e' ▸ HahnSeries.ext (funext fun n => ?_)))) h1.not_lt
  have : z.coeff n = ⟨a, h_mem_745⟩ * y.coeff n := Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) hz)
  change τ (z.coeff n) = 0
  rw [this, map_mul, h_loc_878, zero_mul]

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
