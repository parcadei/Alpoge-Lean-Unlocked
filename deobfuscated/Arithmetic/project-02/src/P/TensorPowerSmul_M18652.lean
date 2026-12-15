import P.Bounded_M82706

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.dedekind_of_number_field_valuation
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma mem_span_of_valuation_tests (h_loc_8341 : dedekind_global_condition_1) (A : Subalgebra E K) (hA : AffineDedekindModel A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.is_dedekind_domain
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have aeval_smul_of_homogeneous_2 : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra eva_108
  have h_loc_11168 : I ≠ ⊤ := fun h => eva_108 (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I h_loc_11168
  obtain ⟨a0, ha0, h_le_1247, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ h_le_1247
  obtain ⟨y, s, h_arg_2803, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero h_arg_2803
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have h_mem_2399 : s ∈ I := by
    rw [hI, aeval_smul_of_homogeneous_2]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have spe_100 : (algebraMap A K s : K) = s := rfl
      rw [e2, spe_100] at e
      field_simp at e
      linear_combination -e
    rw [this, ← aeval_smul_of_homogeneous_2]
    exact hw _ ha0 y
  have h_ne_224 : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle h_mem_2399))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, h_ne_224⟩
  let W := (v.valuation K).valuationSubring
  have h_le_4083 : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W h_le_4083
  obtain ⟨s', h_arg_956, h_le_4980, h_arg_13292⟩ := ((h_loc_8341 K A.toSubring hA.is_dedekind_domain hA.fraction).2.2 W h_le_4083).1 _ hW
  have h_loc_13519 : (⟨s', h_arg_956⟩ : A) ∈ I := by
    rw [hI, aeval_smul_of_homogeneous_2]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', h_arg_956⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, h_arg_13292⟩
  have hmem : (⟨s', h_arg_956⟩ : A) ∈ v.asIdeal := hle h_loc_13519
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', h_arg_956⟩).2 hmem
  have h_mem_553 : s' ∈ W := h_le_4083 h_arg_956
  have hunit : IsUnit (⟨s', h_mem_553⟩ : W) := (W.valuation_eq_one_iff ⟨s', h_mem_553⟩).2 h_le_4980
  have h_ne_zero_1008 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at h_le_4980; exact zero_ne_one h_le_4980
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', h_mem_553⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have h_le_3549 : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h_ne_zero_1008, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h_le_3549 (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma tensor_power_smul (m : ℕ) (c : K) (ω : Ω[K⁄E]) : exists_joint_modular_model E m (c • ω) = c ^ m • exists_joint_modular_model E m ω := by
  unfold exists_joint_modular_model
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.dedekind_of_number_field_valuation
