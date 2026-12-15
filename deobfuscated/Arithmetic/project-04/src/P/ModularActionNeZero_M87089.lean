module
public import P.PrescribedLocalFactors_M01398
public import P.ModularTorsionCoordinate_M25666
public import P.ExistsShiftedFourierExpansion_M27308
public import P.ModularMatrixRelation_M40911
public import P.InvariantFourierFamilyOfValuation_M20448
public import P.MemSubfieldOfFixedEmbeddings_M33985
public import P.LieRepresentationOfAdjointGeneration_M41701
public import P.PlaneInterpolationBound_M07332

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev prime_level_space (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem modular_action_ne_zero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply wed_100
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance prime_level_space.modular_group_residue_action (p : ℕ) :
    MulAction SL(2, ℤ) (prime_level_space p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, modular_action_ne_zero g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def torsion_modular_value (p : ℕ) (a : prime_level_space p) (τ : ℍ) : ℂ :=
  (valuation_exponent_1 a.2 p : ℂ) * modular_torsion_coordinate a.2 p a.1.1 τ

private theorem torsion_value_smul (p : ℕ) (g : SL(2, ℤ)) (a : prime_level_space p) (τ : ℍ) :
    torsion_modular_value p (g • a) τ =
      (valuation_exponent_1 a.2 p : ℂ) * modular_torsion_coordinate a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem fourier_expansion_condition.exists_integral_fourier_shift {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ prime_complex_subring p) (hf : fourier_expansion_condition p A f φ) (B : ℕ) :
    ∃ β : ℕ → prime_complex_subring p, fourier_expansion_condition p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem is_integral_of_monic_root (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem CompatibleReductionLift.modular_bound_of_szpiro (h_loc_8905 : valuation_condition) (h_le_8273 : polynomial_valuation_condition_10) (h_loc_19450 : modular_torsion_coordinate_invariance)
    (h_loc_18205 : torsion_coordinate_fourier_expansion) (h_loc_3615 : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (h_loc_1625 : modular_value_eq_discriminant)
    (hF : sharp_szpiro_conjecture_3) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ prime_complex_subring p, x ∈ ι.fieldRange) (τ : ℍ) (hj : modular_discriminant τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → modular_torsion_coordinate k p v τ ∈ ι.fieldRange) (hL : CompatibleReductionLift t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, h_arg_6318, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.modular_matrix_relation_1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a : T ⊕ prime_level_space p, ∃ β' : ℕ → prime_complex_subring p,
      fourier_expansion_condition p (A + p) (Sum.elim f (torsion_modular_value p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact fourier_expansion_condition.exists_integral_fourier_shift (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, h_loc_1601⟩ := h_loc_18205 w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact fourier_expansion_condition.exists_integral_fourier_shift hφ h_loc_1601 A
  choose β' hβ' using parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (torsion_modular_value p) (g • a) (g • τ') =
      Sum.elim f (torsion_modular_value p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change torsion_modular_value p (g • w) (g • τ') = torsion_modular_value p w τ'
      rw [torsion_value_smul, h_loc_19450]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ prime_level_space p => Sum.elim f (torsion_modular_value p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have h_le_3177 : ∀ a, Sum.elim f (torsion_modular_value p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (torsion_modular_value p) a τ) := by
    intro a
    obtain ⟨P, h_loc_542, hPc, hPe⟩ := invariant_fourier_family_of_valuation h_loc_8905 (Sum.elim f (torsion_modular_value p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact is_integral_of_monic_root _ h_loc_542 hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have h_loc_16184 : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact h_le_3177 (Sum.inl (c i))
  refine mem_subfield_of_fixed_embeddings ι.fieldRange K.toSubfield hFE halg (b i τ) h_loc_16184 fun s hs => ?_
  obtain ⟨g, hg⟩ := fourier_expansion_of_invariance h_loc_8905 h_le_8273 (Sum.elim f (torsion_modular_value p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ h_le_3177 (hFE hj)
    (hs _ hj).symm
  have h_loc_22005 : ∀ (k : Fin 3) v, v ≠ 0 →
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = modular_torsion_coordinate k p v τ := by
    intro k v wed_100
    have hmem : (valuation_exponent_1 k p : ℂ) *
        modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (modular_action_ne_zero g wed_100))
    have h3 : (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, wed_100⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', h_loc_14981, h_loc_7053⟩ := torsion_coordinate_stabilizer_1 h_loc_19450 h_loc_3615 blo_104 h_loc_1625 hF hp τ g h_loc_22005
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, h_loc_7053]
      _ = b i τ := hL.level γ' i h_loc_14981 τ
  have he : (⟨b i τ, h_loc_16184⟩ : K.toSubfield) =
      ⟨Sum.elim f (torsion_modular_value p) (g • Sum.inl (c i)) τ, h_le_3177 _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end Corollaries_1
