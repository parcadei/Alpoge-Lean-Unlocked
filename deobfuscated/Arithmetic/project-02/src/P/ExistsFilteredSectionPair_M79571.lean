import P.MonicSpecializationBound_M58897

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field

namespace ResidueFieldSpecialization
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : ResidueFieldSpecialization F K g)

theorem exists_filtered_section_pair : ∃ (n : ℕ) (e : Fin n → D.V), (LinearIndependent D.κ⟮D.ρ D.φ⟯ fun i => D.ρ (e i)) ∧
    Submodule.span F⟮D.φ.1⟯ (Set.range fun i => (e i).1) = ⊤ := by
  have := D.transcendental_and_finite_dimensional_1.2
  have := D.transcendental_and_finite_dimensional.2
  let b := Module.finBasis D.κ⟮D.ρ D.φ⟯ D.L
  choose e he using fun i => D.exists_theta_mem_mul_with_smul_identity (b i)
  have hl : LinearIndependent D.κ⟮D.ρ D.φ⟯ fun i => D.ρ (e i) := by simpa only [he] using b.linearIndependent
  refine ⟨_, e, hl, (linear_independent_coe_family D.residue_zero_iff_valuation_small D.reduction_mem_adjoin_range
    hl).span_eq_top_of_card_eq_finrank' ?_⟩
  rw [Fintype.card_fin, D.regular.2]

theorem exists_uniform_flat_bound (f : K) : ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  obtain ⟨n, e, hl, hs⟩ := D.exists_filtered_section_pair
  obtain ⟨c, hc⟩ := exists_base_element_of_equal_value D.residue_zero_iff_valuation_small D.reduction_mem_adjoin_range hl (f := f) (hs ▸ Submodule.mem_top)
  obtain ⟨q, -, hq, hqc⟩ := D.monic_specialization_bound c.2
  obtain ⟨a, ha⟩ := D.exists_scalar_same_valuation_of_mem_adjoin hqc
  exact ⟨a, by rw [hc, ← ha, map_mul, hq, one_mul]; rfl⟩

theorem minpoly_coeff_mem_approx_ring {f : K} (hf : f ∈ D.V) (i : ℕ) : ((minpoly F⟮D.φ.1⟯ f).coeff i).1 ∈ D.V := by
  obtain ⟨n, e, hl, hs⟩ := D.exists_filtered_section_pair
  have := D.transcendental_and_finite_dimensional_1.2
  let G := (D.V.comap (algebraMap F⟮D.φ.1⟯ K)).toSubring
  have : IsFractionRing G F⟮D.φ.1⟯ := inferInstanceAs (IsFractionRing (D.V.comap (algebraMap F⟮D.φ.1⟯ K)) _)
  have : IsIntegrallyClosed G := inferInstanceAs (IsIntegrallyClosed (D.V.comap (algebraMap F⟮D.φ.1⟯ K)))
  have hN : ∀ x, x ∈ Submodule.span G (Set.range fun i => (e i).1) ↔ x ∈ D.V := fun x =>
    ⟨fun hx => Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact (e i).2) D.V.zero_mem
      (fun _ _ _ _ => D.V.add_mem _ _) (fun a _ _ h => by
        rw [Subring.smul_def, Algebra.smul_def]; exact D.V.mul_mem _ _ a.2 h) hx,
      mem_integral_span_of_mem_valuation_ring D.residue_zero_iff_valuation_small D.reduction_mem_adjoin_range hl (fun _ h => h) (hs ▸ Submodule.mem_top)⟩
  have hi : IsIntegral G f := isIntegral_of_smul_mem_submodule _
    ((Submodule.ne_bot_iff _).2 ⟨1, (hN 1).2 D.V.one_mem, one_ne_zero⟩) (Submodule.fg_span (Set.finite_range _)) f
    fun x hx => (hN _).2 (D.V.mul_mem _ _ hf ((hN x).1 hx))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮D.φ.1⟯ hi, Polynomial.coeff_map]
  exact ((minpoly G f).coeff i).2

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
