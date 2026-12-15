module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open AbcStatement_1 Matrix MvPolynomial

namespace invariant_eval_in_subfield_1

variable {p : ℕ}

noncomputable def prime_coefficient_family (u : Algebraic_1)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic_1) : prime_coefficient_space p → Algebraic_1
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem torsion_polynomial_specialization (Λ : PeriodPair) (u : Algebraic_1)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic_1) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (torsion_period_value Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (torsion_period_value Λ h a))
    (P : MvPolynomial (prime_coefficient_space p) ℤ) :
    ((aeval (prime_coefficient_family u x y) P : Algebraic_1) : ℂ) = aeval (torsion_weierstrass_value Λ) P := by
  have wed_100 : (fun v => ((prime_coefficient_family u x y v : Algebraic_1) : ℂ)) = torsion_weierstrass_value Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [prime_coefficient_family, torsion_weierstrass_value, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← wed_100]
  exact comp_aeval_apply (prime_coefficient_family u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem galois_action_on_torsion_polynomials (σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1) (u : Algebraic_1)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic_1) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (prime_coefficient_space p) ℤ) :
    σ (aeval (prime_coefficient_family u x y) P) = aeval (prime_coefficient_family u x y) (rename (coefficient_matrix_action g) P) := by
  have wed_100 : (fun v => σ (prime_coefficient_family u x y v)) = prime_coefficient_family u x y ∘ coefficient_matrix_action g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [prime_coefficient_family, coefficient_matrix_action, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← wed_100]
  exact comp_aeval_apply (prime_coefficient_family u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end invariant_eval_in_subfield_1

open invariant_eval_in_subfield_1 in
theorem invariant_eval_in_subfield : invariant_eval_in_subfield_1 := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := residue_auxiliary_polynomial Q S b a k
  have hmem : aeval (prime_coefficient_family (u : Algebraic_1) x y) P ∈ L := by
    refine hfix L _ fun σ h_loc_13210 => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ h_loc_13210
    have hu' : σ (u : Algebraic_1) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h_loc_13210 u u.2
    rw [galois_action_on_torsion_polynomials σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, torsion_polynomial_specialization Λ _ x y hu hxy P⟩

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
