import P.FiltrationBreakpoints_M06414
import P.ExistsCountableAlgClosedCoeffField_M35194

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial NumberField Height Module V.EffectiveForm_1 HeightTransfer_1 Brody_1 ArithmeticExtensions_1

variable {G G₁ G' : ℕ → ℕ}

def height_discriminant_alternative (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : EquivariantResidueModel M), Data_1 g B e ![] → X.Pol_100 g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → residue_model_polynomial_condition X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y → Exceptional_1 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count_1 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem discriminant_error_absorption {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * count_1 B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * count_1 B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (one_le_one_add_log_discr_1 F)))

theorem empty_data_mono {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : Data_1 g B e ![])
    (h : g ≤ s) : Data_1 s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, effective_form_bound_mono h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem exists_countable_alg_closed_coeff_field {m₀ : ℕ → ℕ} (levels : FiltrationBreakpoints m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : ProjectiveHeights_1.height_alternative_with_auxiliary_family G) : height_discriminant_alternative G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.independent_germ_family_bound
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_majorant_1 g
  have neg_eq_of_pairing_le_neg_two : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.Wei_100 B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.valuation_subring_eq_top_of_dim_zero n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.apply_le_iterate_succ (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.apply_le_iterate_succ (hG.lev_100
    (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.apply_le_iterate_succ le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (empty_data_mono hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (exceptional_mono_1 ha) fun h => h.trans (discriminant_error_absorption ha hb)

theorem valuation_bound_of_relation (hG : Num_100 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (exists_supported_symplectic_reduction : polynomial_relation_condition_1 G G₁)
    (field : height_discriminant_alternative G) : log_height_bound_of_nonvanishing G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := exists_supported_symplectic_reduction (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.apply_le_iterate_succ (h₁.add_two_le_majorant_1 g))
  have top : s ≤ G₁^[2] g := (hG.le_iterate_of_growth 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → residue_model_polynomial_condition X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.apply_le_iterate_succ (h₁.lev_100 (top.trans
      (h₁.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.le_iterate_of_growth 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (empty_data_mono hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (exceptional_mono_1 one h)).trans (discriminant_error_absorption (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 X.reconstruction_field s _ X.x X.T ρ rfl hX (effective_form_bound_mono (by omega) hρ) h
  exact free ⟨H, H₀, effective_form_bound_mono one H₁, H₂ F y sp zero⟩

end w_arith.ValuedPolynomialExtensions
