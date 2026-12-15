import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valuation_ideal_statement

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def exists_column_choice_for_det_product (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ ⟨t, ht, mem_base_of_mem_dvr_localizations, polynomial_growth_of_matrix_bounds⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, mem_base_of_mem_dvr_localizations, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem finite_place_sum_of_projective_image polynomial_growth_of_matrix_bounds
  add_mem' := by
    rintro f g ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ ⟨t, ht, mem_base_of_mem_dvr_localizations, polynomial_growth_of_matrix_bounds⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, mem_base_of_mem_dvr_localizations, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht finite_place_sum_of_projective_image) (R.mul_mem hs polynomial_growth_of_matrix_bounds)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem mem_of_uniform_section_bounds {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ exists_column_choice_for_det_product R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem ne_zero_of_valuation_eq_one_1 {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem le_valuation_extension (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ exists_column_choice_for_det_product R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem inv_mem_of_residue_ne_zero {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ exists_column_choice_for_det_product R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (ne_zero_of_valuation_eq_one_1 h)]; exact R.one_mem⟩

theorem log_height_le_of_local_bounds {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ exists_column_choice_for_det_product R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR finite_place_sum_of_projective_image)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end valuation_ideal_statement

theorem valuation_ideal_statement : field_extension_condition_21 := by
  intro h_loc_24236 h_arg_6219 hComp h_arg_10307 h_arg_13078 h_loc_16415 M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.exists_theta_mem_mul_with_smul_identity
  have h_subset_44 : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, h_loc_17032⟩ := M.atlas.cover W h_subset_44
  have h_mem_256 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (h_loc_17032 hx)
  obtain ⟨⟨B, hB, h_loc_22940⟩, u, hu, hu1, h_arg_10579⟩ := h_loc_16415 M Γ c hc h_mem_256
  set A := valuation_ideal_statement.exists_column_choice_for_det_product c.1 W with hA
  have h_le_4083 : ∀ {f}, f ∈ A → f ∈ W := fun hf => valuation_ideal_statement.log_height_le_of_local_bounds h_loc_17032 hf
  have h_loc_24499 : c.1 ≤ A := valuation_ideal_statement.le_valuation_extension c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f h_ne_zero_128 ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩
    have hρ : Γ.ρ ⟨_, h_mem_256 finite_place_sum_of_projective_image⟩ = 0 := by
      have e : (⟨_, h_mem_256 finite_place_sum_of_projective_image⟩ : Γ.V) = ⟨s, h_mem_256 hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, h_ne_zero_128⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := h_arg_10579 ⟨_, h_mem_256 finite_place_sum_of_projective_image⟩ finite_place_sum_of_projective_image hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have h_ne_zero_1094 : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ h_ne_zero_1094
        have lie_bracket_eq_zero_of_ne : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at lie_bracket_eq_zero_of_ne ⊢
        linear_combination lie_bracket_eq_zero_of_ne
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f h_ne_zero_128 h
      refine step f h_ne_zero_128 (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) h_ne_zero_128
  refine ⟨A, ⟨hQ, fun f hf => hWV (h_le_4083 hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (h_le_4083 hf)
    · intro hq
      have h_loc_22689 : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (h_loc_17032 hg)
      obtain ⟨-, -, hloc⟩ := h_loc_24236 Γ.L B.toSubring h_loc_22940.is_dedekind_domain h_loc_22940.fraction
      obtain ⟨s', hs', h_le_4980, h_arg_6006⟩ := (hloc Q h_loc_22689).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := h_arg_6006
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 h_le_4980
      have hs0 : s.1 ≠ 0 := valuation_ideal_statement.ne_zero_of_valuation_eq_one_1 hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (h_le_4083 hfA)⟩, hfA, ?_⟩
      have h_ne_zero_1008 : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at h_le_4980; exact zero_ne_one h_le_4980
      apply mul_left_cancel₀ h_ne_zero_1008
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have h_loc_18103 : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ := hf
    refine ⟨s * f.1, finite_place_sum_of_projective_image, by rw [map_mul, hs1, h_loc_18103, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (valuation_ideal_statement.ne_zero_of_valuation_eq_one_1 h_loc_18103), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (h_arg_6219 M.O M.K c.1 c.2 (M.atlas.exists_chart_for_parameter_fiber c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion h_loc_24499).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, valuation_ideal_statement.inv_mem_of_residue_ne_zero y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (valuation_ideal_statement.ne_zero_of_valuation_eq_one_1 y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, log_height_le_of_size_bound⟩ := z.2
          refine ⟨(⟨_, log_height_le_of_size_bound⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f h_ne_zero_128 a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f h_ne_zero_128 ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨h_loc_19655, -, hmem⟩ := h_arg_10307 M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, h_le_4758⟩ ⟨b, hb, h_loc_13085⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem h_le_4758 b) (A.smul_mem h_loc_13085 a)
        mul_mem' := by
          rintro g h ⟨a, ha, h_le_4758⟩ ⟨b, hb, h_loc_13085⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem h_le_4758 h_loc_13085
        neg_mem' := by
          rintro g ⟨a, ha, h_le_4758⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem h_le_4758⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, h_le_4758⟩ := (hmem g).1 hg
      exact ⟨a, ha, h_loc_24499 h_le_4758⟩
    obtain ⟨h_loc_8341, -, -⟩ :=
      h_loc_24236 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring h_loc_19655.is_dedekind_domain h_loc_19655.fraction
    have hfC : f ∈ C := by
      refine h_loc_8341 C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, h_loc_24499, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ := hf
    exact ⟨s, hs, valuation_ideal_statement.ne_zero_of_valuation_eq_one_1 hs1, valuation_ideal_statement.inv_mem_of_residue_ne_zero hs hs1, finite_place_sum_of_projective_image⟩

end w_arith.SmoothCurve_1
