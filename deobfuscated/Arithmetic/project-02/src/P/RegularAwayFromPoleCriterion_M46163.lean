import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace height_comparison_condition_holds
open PolynomialLinearAlgebra_1 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem smul_mem_of_projector_data {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ differential_tensor_span F m (W : Set K)) : w • ω ∈ differential_tensor_span F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem smul_differential_mem_top (m : ℕ) (t s : K) :
    s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem inv_mem_of_valuation_eq_one_2 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_eq_one_of_mem_inv_1 (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem valuation_algebra_map_eq_one_of_ne_zero_1 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  valuation_eq_one_of_mem_inv_1 W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem order_algebra_map_nonneg (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regular_away_from_pole_algebra j) F⸨X⸩ :=
  Submodule.span (regular_away_from_pole_algebra j) (Set.range fun a : Fin m → regular_away_from_pole_algebra j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem prod_derivatives_mem_span (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regular_away_from_pole_algebra j)
      (Set.range fun a : regular_away_from_pole_algebra j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (prod_derivatives_mem_span j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem laurent_derivative_chain_rule_transfer (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regular_away_from_pole_algebra j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (ten_101 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • exists_joint_modular_model F m (D F K t))
    (W : ValuationSubring K) (h_loc_13004 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf differentiable_matrix_germ using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← differentiable_matrix_germ i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← ten_101 d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => h_loc_13004 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, differentiable_matrix_germ⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← differentiable_matrix_germ, map_mul, mul_assoc]
    · rw [mul_smul]; exact smul_mem_of_projector_data W (h_loc_13004 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem differential_coordinate_of_separating_parameter (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regular_away_from_pole_algebra j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (ten_101 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • exists_joint_modular_model F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • exists_joint_modular_model F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (exists_joint_modular_model F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • exists_joint_modular_model F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ differential_tensor_span F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, wed_100, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, wed_100, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, h_arg_13713, hscv, h_arg_11312⟩ := hloc c hc
    choose exists_injective_matrix_extension h_arg_1851 hsuv h_arg_11774 using fun i => hloc (u i) (hu i)
    have h_loc_23578 : (∏ i, exists_injective_matrix_extension i) ∈ R := Subalgebra.prod_mem R fun i _ => h_arg_1851 i
    set exi_122 := sc * ∏ i, exists_injective_matrix_extension i with analytic_polynomial_condition_of_special_linear
    have h_mem_1054 : exi_122 ∈ R := R.mul_mem h_arg_13713 h_loc_23578
    have h_loc_9333 : W.valuation exi_122 = 1 := by
      rw [analytic_polynomial_condition_of_special_linear, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have h_mem_2560 : exi_122 * c ∈ R := by
      rw [analytic_polynomial_condition_of_special_linear, mul_right_comm]; exact R.mul_mem h_arg_11312 h_loc_23578
    have h_mem_1939 : ∀ i, exi_122 * u i ∈ R := by
      intro i
      rw [analytic_polynomial_condition_of_special_linear, ← Finset.mul_prod_erase Finset.univ exists_injective_matrix_extension (Finset.mem_univ i)]
      have : sc * (exists_injective_matrix_extension i * ∏ k ∈ Finset.univ.erase i, exists_injective_matrix_extension k) * u i =
          (exists_injective_matrix_extension i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, exists_injective_matrix_extension k) := by ring
      rw [this]
      exact R.mul_mem (h_arg_11774 i) (R.mul_mem h_arg_13713 (Subalgebra.prod_mem R fun k _ => h_arg_1851 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep exi_122
    choose embed_doubled_index five_dimensional_bracket using fun i => hsep (exi_122 * u i)
    have hrel : ∀ i, exi_122 ^ 2 * d i = exi_122 * embed_doubled_index i - exi_122 * u i * e0 := by
      intro i
      have h1 : D F K (exi_122 * u i) = (exi_122 * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((five_dimensional_bracket i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • exists_joint_modular_model F m (D F K t) := by
        simp_rw [hd]; rw [ten_101, smul_smul]
      rw [this, he]
    refine ⟨exi_122 * exi_122 ^ (2 * m), R.mul_mem h_mem_1054 (R.pow_mem h_mem_1054 _), by
      rw [map_mul, map_pow, h_loc_9333, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (exi_122 ^ 2 * d i) * dt ∈ Submodule.span (regular_away_from_pole_algebra j)
        (Set.range fun a : regular_away_from_pole_algebra j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (exi_122 ^ 2 * d i) * dt =
          (⟨j exi_122, hRA _ h_mem_1054⟩ : regular_away_from_pole_algebra j) • LaurentSeries.derivative F (j (exi_122 * u i)) -
          (⟨j (exi_122 * u i), hRA _ (h_mem_1939 i)⟩ : regular_away_from_pole_algebra j) • LaurentSeries.derivative F (j exi_122) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (five_dimensional_bracket i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (h_mem_1939 i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ h_mem_1054⟩, rfl⟩))
    have height_bound_prod := prod_derivatives_mem_span j m _ hfac
    have : j (exi_122 * exi_122 ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (exi_122 * c), hRA _ h_mem_2560⟩ : regular_away_from_pole_algebra j) • ∏ i : Fin m, j (exi_122 ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ height_bound_prod
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨evr_100, hb1, hv1, h1⟩ := hx
    obtain ⟨blm_100, hb2, polynomial_span_condition_holds, h2⟩ := hy
    refine ⟨evr_100 * blm_100, R.mul_mem hb1 hb2, by rw [map_mul, hv1, polynomial_span_condition_holds, one_mul], ?_⟩
    have : j (evr_100 * blm_100 * e.symm (x + y)) * dt ^ m =
        (⟨j blm_100, hRA _ hb2⟩ : regular_away_from_pole_algebra j) • (j (evr_100 * e.symm x) * dt ^ m) +
        (⟨j evr_100, hRA _ hb1⟩ : regular_away_from_pole_algebra j) • (j (blm_100 * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, wed_100, h⟩ := hx
    refine ⟨b, hb, wed_100, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regular_away_from_pole_algebra j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valuation_comparison_of_localization (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (over_object : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (h_arg_7105 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (h_loc_4247 : IsCoatom W) (eva_108 : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply eva_108
  have h_inj_100 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (over_object (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, h_mem_1178, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, h_mem_1178⟩ ≠ 0 := fun h0 => hcon ⟨b, h_mem_1178⟩ h0 hbv
    have hav := valuation_algebra_map_eq_one_of_ne_zero_1 P' over_object ha
    have h_le_4639 : P'.valuation b = 1 := by
      have h := hP' ⟨b, h_mem_1178⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (h_inj_100 ⟨_, hbg⟩) (inv_mem_of_valuation_eq_one_2 P' h_le_4639)
  exact ((h_loc_4247.le_iff.1 hle).resolve_left h_arg_7105).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem regular_away_from_pole_criterion (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f)
    (hA : ∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f ∧ j f = y)
    (over_object : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j y ∧ (j y).order < 0)
    (h_ne_zero_699 : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (h_loc_5752 : ∃ eventually_zero_of_wronskian_eq_zero : ValuationSubring K, Over F eventually_zero_of_wronskian_eq_zero ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ eventually_zero_of_wronskian_eq_zero)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (ten_101 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • exists_joint_modular_model F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • exists_joint_modular_model F m (D F K t))
    (hreg : ∀ s : K, s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regular_away_from_pole_algebra j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regular_away_from_pole_algebra j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    character_expansion_condition m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regular_away_from_pole_algebra j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regular_away_from_pole_algebra j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regular_away_from_pole_algebra j := (j.comp R.val).codRestrict (regular_away_from_pole_algebra j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regular_away_from_pole_algebra j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have h_loc_13537 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have h_inj_100 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (h_loc_13537 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, h_loc_2404, h_le_2454⟩ := hy
  have hyR : y ∈ R := (hR y).2 h_loc_2404
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := order_algebra_map_nonneg (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd h_le_2454 (not_lt.2 this)
  have h_ne_181 : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := h_loc_13537 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      valuation_eq_one_of_mem_inv_1 _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have h_inj_42 : Function.Injective j := j.toRingHom.injective
  have h_loc_1659 : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨h_loc_16179, N, hN⟩
    let pair_eq_code_of_equality : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have eq_zero_of_rat_mul_integral : ∀ i, χ i (ι pair_eq_code_of_equality) = 0 := fun i => by
      show κ i pair_eq_code_of_equality = 0
      simp only [pair_eq_code_of_equality, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have h_ne_zero_1045 : (pair_eq_code_of_equality : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [h_loc_1659]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      laurent_derivative_chain_rule_transfer j t m R hsurj hsep hch ten_101 ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι pair_eq_code_of_equality) eq_zero_of_rat_mul_integral)
    rw [hι] at hg
    have h_loc_13787 : j (pair_eq_code_of_equality : K) ≠ 0 := (map_ne_zero_iff _ h_inj_42).2 h_ne_zero_1045
    have hη : η = j (g / (pair_eq_code_of_equality : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (pair_eq_code_of_equality : K) ^ N, hη, fun W h_inj_58 h_le_1248 => ?_⟩
    set s := g / (pair_eq_code_of_equality : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have h_loc_13004 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W h_le_1248 hneg
      by_cases h_ne_176 : W = ⊤
      · subst h_ne_176; exact smul_differential_mem_top m t s
      obtain ⟨hloc, h_loc_4247⟩ := over_object W h_loc_13004
      have commuting_matrix_polynomial_relation : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        valuation_comparison_of_localization R W (P i) (κ i) (hP i).1 (h_loc_13537 i) (h_ne_181 i) hloc (h_loc_4247 h_ne_176)
          (fun h => h_inj_58 ⟨i, h.symm⟩)
      choose group_action_of_lie_data h_ne_zero_1 h_arg_6230 using commuting_matrix_polynomial_relation
      let f : R := ∏ i, group_action_of_lie_data i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, group_action_of_lie_data i : R) : K) = 1
        rw [h_loc_1659, map_prod]
        exact Finset.prod_eq_one fun i _ => h_arg_6230 i
      have h_mem_1113 : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (h_ne_zero_1 i)
      obtain ⟨g', hg', h_mem_296⟩ := laurent_derivative_chain_rule_transfer j t m R hsurj hsep hch ten_101 W h_loc_13004 _ (hN (ι f) h_mem_1113)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have h_loc_24954 : g' = (f : K) ^ N * s :=
        h_inj_42 (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have h_loc_6604 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • exists_joint_modular_model F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • exists_joint_modular_model F m (D F K t)) := by
        rw [h_loc_24954, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ h_loc_6604)]
      rw [hs]
      refine smul_mem_of_projector_data W (inv_mem_of_valuation_eq_one_2 W ?_) h_mem_296
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have h_loc_2337 : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => h_ne_zero_699 W h_le_1248 hneg f h⟩
      rw [h_loc_2337, hreg]
      rw [← hη]
      exact h_loc_16179
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨eventually_zero_of_wronskian_eq_zero, h_arg_9573, h_ne_zero_699⟩ := h_loc_5752
    have h_loc_13457 : eventually_zero_of_wronskian_eq_zero ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := h_inj_100 i ⟨y, hyR⟩
      rw [hi, ← h_ne_zero_699] at this
      exact absurd h_le_2454 (not_lt.2 this)
    have h_loc_19665 : (eventually_zero_of_wronskian_eq_zero : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (h_ne_zero_699 f).symm
    have h_loc_16179 := hs eventually_zero_of_wronskian_eq_zero h_loc_13457 h_arg_9573
    rw [h_loc_19665, hreg] at h_loc_16179
    refine ⟨h_loc_16179, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W h_loc_13004 h_inj_58 =>
      differential_coordinate_of_separating_parameter j t m R hRA hsep hinj hch ten_101 hbij W (over_object W h_loc_13004).1 s
        (hs W h_inj_58 fun c => h_loc_13004 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, h_mem_1178, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => h_ne_181 i hi)
      intro h
      have h_loc_14671 : (⟨b, h_mem_1178⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at h_loc_14671
      have : b = 0 := congrArg Subtype.val h_loc_14671
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, blo_104⟩ => ?_
      by_cases h_loc_16021 : J = ⊥
      · exact absurd (eq_bot_iff.2 (h_loc_16021 ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, blo_104, h_loc_16021⟩
      let matrix_pair_compatible_1 := (v.valuation K).valuationSubring
      have h_loc_1972 : (R : Set K) ⊆ matrix_pair_compatible_1 := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, matrix_pair_compatible_1.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, matrix_pair_compatible_1.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases h_arg_14288 : matrix_pair_compatible_1 ∈ Set.range P
      · obtain ⟨i, hi⟩ := h_arg_14288
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := h_loc_13537 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, h_mem_1178, hbv, hb⟩ := hlocal matrix_pair_compatible_1 h_loc_1972 h_arg_14288
        exact absurd (hIJ (show (⟨b, h_mem_1178⟩ : R) ∈ I from hb)) (hJ2 ⟨b, h_mem_1178⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, differentiable_matrix_germ⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext differentiable_matrix_germ
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, differentiable_matrix_germ] at h
    exact h

end

end height_comparison_condition_holds

theorem height_comparison_condition_holds : height_comparison_condition_4 := by
  intro hG hPow h_le_3895 _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have h_loc_12620 : sharp_mordell_conjecture F K := hK.1
  obtain ⟨hfin, -, h_arg_1224⟩ := hG.finite_index_condition_42 F K h_loc_12620
  have h_loc_15406 : valuation_tuple_condition F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have h_loc_22252 := h_arg_1224 t h_loc_15406
  obtain ⟨hbij, ten_101⟩ := hPow F K h_loc_12620 t m h_loc_15406
  obtain ⟨hdt, hch⟩ := h_le_3895 F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : PolynomialLinearAlgebra_1.rational_bivariate_degree_condition F K (Module.finrank F (joint_arithmetic_bounds F K)) :=
    ((hG.algebra_extension_condition F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, h_ne_zero_699⟩ := hG.absolute_value_extension_laws F K _ j hgen hz
  obtain ⟨y, h_loc_2404, h_le_2454⟩ := hG.dedekind_condition_6 F K _ j hgen hz
  have h_loc_18241 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := height_comparison_condition_holds.order_algebra_map_nonneg (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd h_le_2454 (not_lt.2 this)
  obtain ⟨hcov, h_loc_5877, -⟩ := hG.valuation_submodule_condition_4 F K h_loc_12620 y h_loc_18241
  have h_loc_17024 := hcov.1.is_dedekind_domain
  have hfr := hcov.1.fraction
  have h_loc_17684 := hG.dedekind_condition_7 K (w_arith.SmoothCurve_1.exists_seq_lift_with_algebraic_extension F y).toSubring h_loc_17024 hfr
  have hyR : y ∈ w_arith.SmoothCurve_1.exists_seq_lift_with_algebraic_extension F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ w_arith.SmoothCurve_1.exists_seq_lift_with_algebraic_extension F y ↔ w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f := by
    intro f
    constructor
    · intro hf Q hQF h_arg_1098
      exact (h_loc_5877 Q hQF).2 (h_loc_2404 Q hQF h_arg_1098) hf
    · intro hf
      refine h_loc_17684.1 _ le_rfl f fun W hW => ?_
      have h_le_1248 : Over F W := fun c => hW ((w_arith.SmoothCurve_1.exists_seq_lift_with_algebraic_extension F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W h_le_1248 hneg
      · push Not at hneg
        exact absurd h_le_2454 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨eventually_zero_of_wronskian_eq_zero, h_arg_14036, h_arg_8950⟩ := (hG.valuation_condition_6 F K).2 j
  exact height_comparison_condition_holds.regular_away_from_pole_criterion j t m (w_arith.SmoothCurve_1.exists_seq_lift_with_algebraic_extension F y) hR hA
    (fun W h_loc_13004 => ⟨(h_loc_17684.2.2 W h_loc_13004).1, fun h => ((h_loc_17684.2.2 W h_loc_13004).2 h).2⟩)
    ⟨y, h_loc_2404, h_le_2454⟩ h_ne_zero_699 ⟨eventually_zero_of_wronskian_eq_zero, h_arg_14036.1, h_arg_8950⟩
    (fun u => (h_loc_22252.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => h_loc_22252.1 h)
    (fun u d h => (hch u d).1 h) hdt ten_101 hbij hreg n χ P hP η

end w_arith.SmoothCurve_1
