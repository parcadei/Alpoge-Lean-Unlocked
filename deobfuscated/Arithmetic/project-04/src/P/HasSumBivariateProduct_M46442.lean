module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
public import P.HasSumBivariateProduct_M27732
public import P.ExpansionConstMul_M10997
public import P.DistNnrealSmul_M06384

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

variable {L : Type} [Field L] [NumberField L]

local instance : Finset.HasAntidiagonal (ℕ × ℕ) where
  antidiagonal q := (Finset.HasAntidiagonal.antidiagonal q.1 ×ˢ Finset.HasAntidiagonal.antidiagonal q.2).map
    (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ).toEmbedding
  mem_antidiagonal {q u} := by
    obtain ⟨⟨a, b⟩, c, d⟩ := u
    simp only [Finset.mem_map_equiv, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    simp [Prod.ext_iff]

private theorem has_sum_bivariate_product {x y : ℕ × ℕ → ℂ} {T S X Y : ℂ}
    (hx : HasSum (fun q => x q * T ^ q.1 * S ^ q.2) X)
    (hy : HasSum (fun q => y q * T ^ q.1 * S ^ q.2) Y) :
    HasSum (fun q => (∑ u ∈ Finset.HasAntidiagonal.antidiagonal q, x u.1 * y u.2) * T ^ q.1 * S ^ q.2) (X * Y) := by
  set f : ℕ × ℕ → ℂ := fun q => x q * T ^ q.1 * S ^ q.2 with hf
  set g : ℕ × ℕ → ℂ := fun q => y q * T ^ q.1 * S ^ q.2 with hg
  have hfx : Summable fun q => ‖f q‖ := summable_norm_iff.2 hx.summable
  have hfy : Summable fun q => ‖g q‖ := summable_norm_iff.2 hy.summable
  have hfg : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hfx hfy
  have hs : Summable fun q => ∑ u ∈ Finset.HasAntidiagonal.antidiagonal q, f u.1 * g u.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hfg
  have ht : (∑' q, f q) * (∑' q, g q) = ∑' q, ∑ u ∈ Finset.HasAntidiagonal.antidiagonal q, f u.1 * g u.2 :=
    hx.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hy.summable hfg
  rw [hx.tsum_eq, hy.tsum_eq] at ht
  rw [ht]
  convert hs.hasSum using 2 with q
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hu]
  simp only [hf, hg, Prod.fst_add, Prod.snd_add, pow_add]
  ring

private theorem bivariate_q_expansion_mul {R : Type} [CommRing R] [Algebra R ℂ] {N a b a' b' : ℕ}
    {c d : ℕ → ℕ → R} {f g : ℍ → ℍ → ℂ} (hf : ModularForm.has_bivariate_q_expansion N a b c f)
    (hg : ModularForm.has_bivariate_q_expansion N a' b' d g) :
    ModularForm.has_bivariate_q_expansion N (a + a') (b + b')
      (fun k l => ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (k, l), c u.1.1 u.1.2 * d u.2.1 u.2.2)
      fun τ σ => f τ σ * g τ σ := by
  intro τ σ
  convert has_sum_bivariate_product (x := fun q => algebraMap R ℂ (c q.1 q.2))
    (y := fun q => algebraMap R ℂ (d q.1 q.2)) (hf τ σ) (hg τ σ) using 1
  · funext q
    simp only [map_sum, map_mul]
  · ring

private theorem kernel_expansion_over_subring {S : Type} [CommRing S] [Algebra S ℂ]
    {p : ℕ} [Fact p.Prime] (hcyc : ∀ z ∈ prime_complex_subring p, ∃ a : S, algebraMap S ℂ a = z)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    {ψ₁ : Matrix (Fin 2) (Fin 2) (ZMod p)} (dif_105 : ψ₁.det = t) :
    ∃ c : ℕ → ℕ → S, ModularForm.has_bivariate_q_expansion p A A c (R ψ₁) := by
  obtain ⟨ζ', G, -, hG⟩ := hR.filtered_independent_frame ψ₁ ∅ dif_105 (by simp)
  set e : ℕ × ℕ → Fin 2 →₀ ℕ := fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2 with he
  have he0 : ∀ q, e q 0 = q.1 := fun q => by simp [he]
  have he1 : ∀ q, e q 1 = q.2 := fun q => by simp [he]
  have hco_100 : ∀ q : ℕ × ℕ, ∃ a : S, algebraMap S ℂ a =
      ((MvPowerSeries.coeff (e q) G : prime_complex_subring p) : ℂ) := fun q => hcyc _ (SetLike.coe_mem _)
  choose c hc using hco_100
  refine ⟨fun k l => c (k, l), fun z₁ z₂ => ?_⟩
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
  set T : ℂ := Function.Periodic.qParam p z₁ with hT
  set U : ℂ := Function.Periodic.qParam p z₂ with hU
  have h_ne_zero_1195 : ∀ i i', HasSum (fun q : ℕ × ℕ => (β i q.1 : ℂ) * (β i' q.2 : ℂ) * T ^ q.1 * U ^ q.2)
      ((T ^ A * b i z₁) * (U ^ A * b i' z₂)) := by
    intro i i'
    have hF : HasSum (fun k => (β i k : ℂ) * T ^ k) (T ^ A * b i z₁) := (hR.expansion i).2 z₁
    have hG' : HasSum (fun k => (β i' k : ℂ) * U ^ k) (U ^ A * b i' z₂) := (hR.expansion i').2 z₂
    have h1 : Summable fun k => ‖(β i k : ℂ) * T ^ k‖ := summable_norm_iff.2 hF.summable
    have h2 : Summable fun k => ‖(β i' k : ℂ) * U ^ k‖ := summable_norm_iff.2 hG'.summable
    have hs := summable_mul_of_summable_norm h1 h2
    convert hF.mul hG' hs using 2 with q
    ring
  have hsum := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    (h_ne_zero_1195 i i').mul_left (m ψ₁ i i' : ℂ)
  rw [← hasSum_mul_left_iff hn]
  convert hsum using 1
  · funext q
    have hq := congrArg (fun x : prime_complex_subring p => (x : ℂ)) (hG (e q))
    simp only [Finset.prod_empty, mul_one, he0, he1] at hq
    push_cast at hq
    rw [hc q, show (n : ℂ) * (((MvPowerSeries.coeff (e q) G : prime_complex_subring p) : ℂ) * T ^ q.1 * U ^ q.2) =
        ((n : ℂ) * ((MvPowerSeries.coeff (e q) G : prime_complex_subring p) : ℂ)) * (T ^ q.1 * U ^ q.2) by ring,
      ← hq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  · rw [show T ^ A * U ^ A * R ψ₁ z₁ z₂ = (T ^ A * U ^ A) * R ψ₁ z₁ z₂ from rfl, ← mul_assoc,
      mul_comm (n : ℂ), mul_assoc, hR.tensor ψ₁ z₁ z₂ dif_105, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring

private lemma univ_multiset_map_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (G : β → ℂ) :
    (Finset.univ.val.map fun i => G (e i)) = Finset.univ.val.map G := by
  have h := congrArg Finset.val (Finset.map_univ_equiv e)
  rw [Finset.map_val] at h
  rw [← h, Multiset.map_map]
  rfl

omit [NumberField L] in
private theorem integral_matrix_expansion_bound (h_le_3344 : dedekind_domain_and_field_condition) {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) {T₁ T₂ : ℍ → ℂ}
    (hl₁ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₁ (γ • z) = T₁ z)
    (hl₂ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (γ • z) = T₂ z)
    (he₁ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₁ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1)
    (he₂ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₂ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) :
    ∃ (d : ℕ) (F : Fin d → ℍ → ℍ → ℂ) (P : ℕ → MvPolynomial (Fin 2) K),
      (∀ k e, v' ((P k).coeff e) ≤ 1) ∧
      (∀ k z₁ z₂, (Finset.univ.val.map fun i => F i z₁ z₂).esymm k =
        MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] ((P k).map K.subtype)) ∧
      (∃ i, ∀ z₁ z₂, F i z₁ z₂ = R ψ z₁ z₂ * T₁ z₁ * T₂ z₂) ∧
      ∀ i, ∃ g h : SL(2, ℤ), ∀ z₁ z₂,
        F i z₁ z₂ = R ψ (g • z₁) (h • z₂) * T₁ (g • z₁) * T₂ (h • z₂) := by
  classical
  let _ : Algebra v'.integer ℂ := (K.subtype.comp v'.integer.subtype).toAlgebra
  have hcyc : ∀ z ∈ prime_complex_subring p, ∃ a : v'.integer, ((a : K) : ℂ) = z := by
    set u : ℂ := ZMod.stdAddChar (1 : ZMod p) with hu
    have height_linear_forms_le : u ^ p = 1 := by
      rw [hu, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one height_linear_forms_le
    have h_loc_12531 : u ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have hx : v' ⟨u, h_loc_12531⟩ ≤ 1 := by
      have h1 : (⟨u, h_loc_12531⟩ : K) ^ p = 1 := Subtype.ext (by simp [height_linear_forms_le])
      exact (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, h1, map_one])
    have hle : prime_complex_subring p ≤ v'.integer.map K.subtype :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 (Subring.mem_map.2 ⟨⟨u, h_loc_12531⟩, hx, rfl⟩))
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨⟨k, hk⟩, rfl⟩
  set red : SL(2, ℤ) →* SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
    with h_loc_10644
  have h_loc_11856 : ∀ γ : SL(2, ℤ), ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      γ.1.map ((↑) : ℤ → ZMod p) := fun γ => rfl
  set H := red.range with hH
  have hlift : ∀ x : H, ∃ g : SL(2, ℤ), red g = x := fun x => x.2
  choose lift hlift using hlift
  have bounded_field_representation_one : ∀ {γ : SL(2, ℤ)}, red γ = 1 → γ.1.map ((↑) : ℤ → ZMod p) = 1 := fun h => by
    rw [← h_loc_11856, h]
    rfl
  have h_loc_19963 : ∀ {g g' : SL(2, ℤ)}, red g = red g' → red (g * g'⁻¹) = 1 := fun h => by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have aeval_smul_of_homogeneous_2 : ∀ (g g' : SL(2, ℤ)) (z : ℍ), g • z = (g * g'⁻¹) • g' • z := fun g g' z => by
    rw [mul_smul, inv_smul_smul]
  set F₀ : H × H → ℍ → ℍ → ℂ := fun i z₁ z₂ => R ψ (lift i.1 • z₁) (lift i.2 • z₂) *
    T₁ (lift i.1 • z₁) * T₂ (lift i.2 • z₂) with hF₀
  have h_loc_11051 : ∀ (g h : SL(2, ℤ)) (x y : H), red g = x → red h = y → ∀ z₁ z₂,
      R ψ (g • z₁) (h • z₂) * T₁ (g • z₁) * T₂ (h • z₂) = F₀ (x, y) z₁ z₂ := by
    intro g h x y hx hy z₁ z₂
    have h₁ := h_loc_19963 (g := g) (g' := lift x) (by rw [hx, hlift])
    have h₂ := h_loc_19963 (g := h) (g' := lift y) (by rw [hy, hlift])
    simp only [hF₀]
    rw [aeval_smul_of_homogeneous_2 g (lift x), aeval_smul_of_homogeneous_2 h (lift y), hl₁ _ (bounded_field_representation_one h₁), hl₂ _ (bounded_field_representation_one h₂),
      (hR.filtration_transport_of_isometry ψ _ 1 _ _ hψ).2, bounded_field_representation_one h₁, mul_one]
    have h3 := (hR.filtration_transport_of_isometry ψ 1 (h * (lift y)⁻¹) (lift x • z₁) (lift y • z₂) hψ).1
    rw [bounded_field_representation_one h₂, one_mul] at h3
    rw [h3]
  have h_le_562 : ∀ γ δ : SL(2, ℤ), ∃ σ : Equiv.Perm (H × H), ∀ i z₁ z₂,
      F₀ i (γ • z₁) (δ • z₂) = F₀ (σ i) z₁ z₂ := by
    intro γ δ
    refine ⟨Equiv.prodCongr (Equiv.mulRight ⟨red γ, γ, rfl⟩) (Equiv.mulRight ⟨red δ, δ, rfl⟩),
      fun i z₁ z₂ => ?_⟩
    simp only [hF₀, ← mul_smul]
    exact h_loc_11051 _ _ _ _ (by rw [map_mul, hlift]; rfl) (by rw [map_mul, hlift]; rfl) z₁ z₂
  have h_loc_3737 : ∀ g h : SL(2, ℤ), ∃ c : ℕ → ℕ → v'.integer,
      ModularForm.has_bivariate_q_expansion p A A c fun z₁ z₂ => R ψ (g • z₁) (h • z₂) := by
    intro g h
    set ψ₁ := ((red h⁻¹ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (ψ * (red g : Matrix (Fin 2) (Fin 2) (ZMod p))) with hψ₁
    have dif_105 : ψ₁.det = t := by
      rw [hψ₁, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, hψ, one_mul, mul_one]
    have homogeneous_component_mem_move : ∀ z₁ z₂, R ψ (g • z₁) (h • z₂) = R ψ₁ z₁ z₂ := by
      intro z₁ z₂
      have h1 := (hR.filtration_transport_of_isometry ψ g 1 z₁ (h • z₂) hψ).2
      have h2 := (hR.filtration_transport_of_isometry ψ₁ 1 h z₁ z₂ dif_105).1
      have h3 : h.1.map ((↑) : ℤ → ZMod p) * ψ₁ = ψ * g.1.map ((↑) : ℤ → ZMod p) := by
        rw [hψ₁, ← Matrix.mul_assoc, ← h_loc_11856, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
          mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, h_loc_11856]
      rw [h1, ← h3, h2]
    obtain ⟨c, hc⟩ := kernel_expansion_over_subring (S := v'.integer)
      (fun z hz => hcyc z hz) hR dif_105
    exact ⟨c, fun z₁ z₂ => by simpa only [homogeneous_component_mem_move] using hc z₁ z₂⟩
  have h_loc_15738 : ∀ (T : ℍ → ℂ), (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ),
      fourier_expansion_condition p B (fun z => T (γ • z)) φ ∧ ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) →
      ∃ B : ℕ, ∀ x : H, ∃ c : ℕ → v'.integer,
        ModularForm.has_fourier_expansion_1 p B c fun z => T (lift x • z) := by
    intro T hT
    have h1 : ∀ x : H, ∃ (B : ℕ) (c : ℕ → v'.integer),
        ModularForm.has_fourier_expansion_1 p B c fun z => T (lift x • z) := by
      intro x
      obtain ⟨B, φ, hφ, wed_100⟩ := hT (lift x)
      choose hK' hv' using wed_100
      exact ⟨B, fun k => ⟨⟨φ k, hK' k⟩, hv' k⟩, hφ.2⟩
    choose B c hc using h1
    refine ⟨Finset.univ.sup B, fun x => ?_⟩
    have h := (hc x).matrix_fourier_expansion_add_bound (Finset.univ.sup B - B x)
    rw [Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ x))] at h
    exact ⟨_, h⟩
  obtain ⟨B₁, hB₁⟩ := h_loc_15738 T₁ he₁
  obtain ⟨B₂, hB₂⟩ := h_loc_15738 T₂ he₂
  have hmem : ∀ i : H × H, ∃ c : ℕ → ℕ → v'.integer,
      ModularForm.has_bivariate_q_expansion p (A + B₁) (A + B₂) c (F₀ i) := by
    intro i
    obtain ⟨nat_matrix_to_real, hcR⟩ := h_loc_3737 (lift i.1) (lift i.2)
    obtain ⟨c₁, hc₁⟩ := hB₁ i.1
    obtain ⟨c₂, hc₂⟩ := hB₂ i.2
    have h := bivariate_q_expansion_mul hcR (ModularForm.has_bivariate_q_expansion.cancel_nonzero_differentiable_factor hc₁ hc₂)
    rw [show (fun z₁ z₂ => R ψ (lift i.1 • z₁) (lift i.2 • z₂) *
        (T₁ (lift i.1 • z₁) * T₂ (lift i.2 • z₂))) = F₀ i by
      funext z₁ z₂
      simp only [hF₀, mul_assoc]] at h
    exact ⟨_, h⟩
  choose cm commute_adjoin_of_commute_pow using hmem
  have exists_mvpolynomial_of_bivariate : ∀ k, ∃ P : MvPolynomial (Fin 2) v'.integer, ∀ z₁ z₂,
      (Finset.univ.val.map fun i => F₀ i z₁ z₂).esymm k = MvPolynomial.aeval ![modular_discriminant z₁, modular_discriminant z₂] P := by
    intro k
    obtain ⟨c, -, hc⟩ := ModularForm.has_bivariate_q_expansion.exists_q_expansion_ideal_pow ⊤ (fun _ _ _ => Submodule.mem_top)
      commute_adjoin_of_commute_pow k
    have hinv : ∀ (γ δ : SL(2, ℤ)) z₁ z₂, (Finset.univ.val.map fun i => F₀ i (γ • z₁) (δ • z₂)).esymm k =
        (Finset.univ.val.map fun i => F₀ i z₁ z₂).esymm k := by
      intro γ δ z₁ z₂
      obtain ⟨σ, hσ⟩ := h_le_562 γ δ
      simp only [hσ]
      rw [univ_multiset_map_equiv σ fun i => F₀ i z₁ z₂]
    obtain ⟨P, -, -, -, hP⟩ := h_le_3344 v'.integer ⊤ p _ _ c _ (Fact.out : p.Prime).pos
      (fun γ z₁ z₂ => by simpa using hinv γ 1 z₁ z₂) (fun δ z₁ z₂ => by simpa using hinv 1 δ z₁ z₂)
      (fun _ _ => Submodule.mem_top) hc
    exact ⟨P, hP⟩
  choose P hP using exists_mvpolynomial_of_bivariate
  set eq := Fintype.equivFin (H × H) with heq
  refine ⟨Fintype.card (H × H), fun i => F₀ (eq.symm i), fun k => (P k).map v'.integer.subtype,
    fun k e => ?_, fun k z₁ z₂ => ?_, ⟨eq (1, 1), fun z₁ z₂ => ?_⟩, fun i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact ((P k).coeff e).2
  · rw [univ_multiset_map_equiv eq.symm fun i => F₀ i z₁ z₂, hP, MvPolynomial.map_map,
      MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  · beta_reduce
    rw [Equiv.symm_apply_apply, ← h_loc_11051 1 1 1 1 (map_one red) (map_one red), one_smul, one_smul]
  · exact ⟨lift (eq.symm i).1, lift (eq.symm i).2, fun z₁ z₂ => rfl⟩

theorem integral_fourier_basis_matrix_estimate
    (h_le_3344 : dedekind_domain_and_field_condition) {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)} {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (ring_hom_ext_of_surjective_mod : extends_prime_valuation ι w K hK v')
    {τ₁ τ₂ : ℍ} (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X τ₁ τ₂ ∧ -X ∉ s) {T₁ T₂ : ℍ → ℂ}
    (hl₁ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₁ (γ • z) = T₁ z)
    (hl₂ : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (γ • z) = T₂ z)
    (he₁ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₁ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1)
    (he₂ : ∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T₂ (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1)
    (hv₁ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₁ ≠ γ • τ₁) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₁) ≤ ε →
        ‖T₁ z‖ ≤ C * ε ^ (N * s.card))
    (hv₂ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₂ ≠ γ • τ₂) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₂) ≤ ε →
        ‖T₂ z‖ ≤ C * ε ^ (N * s.card)) :
    ∃ Q : Polynomial (MvPolynomial (Fin 2) K), Q.Monic ∧
      (∀ i (e : Fin 2 →₀ ℕ), v' ((Q.coeff i).coeff e) ≤ 1) ∧
      (∀ i, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
        ‖MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] (MvPolynomial.map K.subtype (Q.coeff i))‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * s.card))) ∧
      ∀ (z₁ z₂ : ℍ) (h₁ : modular_discriminant z₁ ∈ K) (h₂ : modular_discriminant z₂ ∈ K) (h : R ψ z₁ z₂ * T₁ z₁ * T₂ z₂ ∈ K),
        (Q.map (MvPolynomial.eval (![⟨_, h₁⟩, ⟨_, h₂⟩] : Fin 2 → K))).eval ⟨_, h⟩ = 0 := by
  classical
  obtain ⟨d, F, P, h_loc_12157, h_loc_20946, ⟨i₀, hi₀⟩, hFg⟩ :=
    integral_matrix_expansion_bound h_le_3344 hζ hR ψ hψ K hK v' hl₁ hl₂ he₁ he₂
  have hc₁ : Continuous T₁ := by
    obtain ⟨B, φ, hφ, -⟩ := he₁ 1
    simpa using hφ.1.continuous
  have hc₂ : Continuous T₂ := by
    obtain ⟨B, φ, hφ, -⟩ := he₂ 1
    simpa using hφ.1.continuous
  set μ := N * s.card with hμ
  have hmem : ∀ i, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε →
      dist z₂ τ₂ ≤ ε → ‖F i z₁ z₂‖ ≤ C * ε ^ μ := by
    intro i
    obtain ⟨g, h, hgh⟩ := hFg i
    obtain ⟨C, r₀, hr₀, hC⟩ :=
      modular_matrix_family_relation hR ψ hψ s hs hc₁ hc₂ hv₁ hv₂ g h
    exact ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => (hgh z₁ z₂).symm ▸ hC z₁ z₂ ε hε h₁ h₂⟩
  choose ChainMatrixConditions cusp_norm_bounds hrf hCf using hmem
  have eva_108 : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  set r₁ := Finset.univ.inf' eva_108 cusp_norm_bounds with hr₁
  have h_lt_997 : 0 < r₁ := (Finset.lt_inf'_iff eva_108).2 fun i _ => hrf i
  set FilteredCoefficientConditions := ∑ i, |ChainMatrixConditions i| with mem_of_coeff_mem
  have h_loc_14170 : 0 ≤ FilteredCoefficientConditions := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h_le_3971 : ∀ i (z₁ z₂ : ℍ) (ε : ℝ), ε < r₁ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖F i z₁ z₂‖ ≤ FilteredCoefficientConditions * ε ^ μ := by
    intro i z₁ z₂ ε hε h₁ h₂
    have hε0 : 0 ≤ ε := dist_nonneg.trans h₁
    refine (hCf i z₁ z₂ ε (hε.trans_le (Finset.inf'_le _ (Finset.mem_univ i))) h₁ h₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 _)
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |ChainMatrixConditions i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  set E : ℕ → ℍ → ℍ → ℂ := fun k z₁ z₂ => (Finset.univ.val.map fun i => F i z₁ z₂).esymm k with hE
  have h_le_4664 : ∀ k (z₁ z₂ : ℍ) (ε : ℝ), ε < r₁ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖E k z₁ z₂‖ ≤ ((Finset.univ : Finset (Fin d)).powersetCard k).card * FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
    intro k z₁ z₂ ε hε h₁ h₂
    have hε0 : 0 ≤ ε := dist_nonneg.trans h₁
    simp only [hE]
    rw [Finset.esymm_map_val]
    refine (norm_sum_le _ _).trans ?_
    have h_loc_5629 : ∀ u ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        ‖∏ i ∈ u, F i z₁ z₂‖ ≤ FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
      intro u hu
      rw [Finset.mem_powersetCard] at hu
      rw [norm_prod]
      calc ∏ i ∈ u, ‖F i z₁ z₂‖ ≤ ∏ _i ∈ u, FilteredCoefficientConditions * ε ^ μ :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h_le_3971 i z₁ z₂ ε hε h₁ h₂
        _ = FilteredCoefficientConditions ^ k * ε ^ (k * μ) := by
          rw [Finset.prod_const, hu.2, mul_pow, ← pow_mul, mul_comm μ k]
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  set c : Fin d → MvPolynomial (Fin 2) K :=
    fun i => MvPolynomial.C ((-1) ^ (d - (i : ℕ))) * P (d - (i : ℕ)) with hc
  set Q : Polynomial (MvPolynomial (Fin 2) K) :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hQ
  have exists_weighted_homogeneous_monic_relation : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt c
  have h_monic_31 : Q.Monic := Polynomial.monic_X_pow_add exists_weighted_homogeneous_monic_relation
  have h_loc_7783 : Q.natDegree = d := by
    rw [hQ, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have hcoeff : ∀ k, Q.coeff k = if k = d then 1 else if hk : k < d then c ⟨k, hk⟩ else 0 := by
    intro k
    rw [hQ, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_right hk.ne, ite_eq_right hk.ne, dite_eq_left hk, ite_eq_left rfl,
        zero_add]
    · rw [Finset.sum_eq_zero fun (i : Fin d) _ => ite_eq_right fun (h : k = (i : ℕ)) => hk (h ▸ i.2), dite_eq_right hk, add_zero]
  have hv1 : ∀ k : ℕ, v' ((-1 : K) ^ k) = 1 := fun k => by
    rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have h_loc_21616 : ∀ (k : ℕ) (hk : k < d) (z₁ z₂ : ℍ),
      MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] (MvPolynomial.map K.subtype (c ⟨k, hk⟩)) =
        (-1) ^ (d - k) * E (d - k) z₁ z₂ := by
    intro k hk z₁ z₂
    simp only [hc, hE, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, ← h_loc_20946]
    simp
  refine ⟨Q, h_monic_31, fun i e => ?_, fun i => ?_, fun z₁ z₂ h₁ h₂ h => ?_⟩
  · rw [hcoeff]
    split_ifs with h1 h2
    · rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
    · rw [hc, MvPolynomial.coeff_C_mul, map_mul, hv1, one_mul]
      exact h_loc_12157 _ e
    · simp
  · rw [h_loc_7783]
    by_cases hi : i < d
    · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((Finset.univ : Finset (Fin d)).powersetCard (d - i)).card *
          FilteredCoefficientConditions ^ (d - i) := ⟨_, rfl⟩
      refine ⟨C, r₁, h_lt_997, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
      rw [hcoeff, ite_eq_right hi.ne, dite_eq_left hi, h_loc_21616, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, hC]
      exact h_le_4664 _ z₁ z₂ ε hε h₁ h₂
    · refine ⟨1, 1, one_pos, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
      rw [Nat.sub_eq_zero_of_le (not_lt.1 hi), zero_mul, pow_zero, hcoeff]
      split_ifs <;> simp
  ·
    apply K.subtype_injective
    set x : Fin 2 → K := ![⟨_, h₁⟩, ⟨_, h₂⟩] with hx
    have hcomp : (K.subtype : K →+* ℂ).comp (MvPolynomial.eval x) =
        (MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂]).comp (MvPolynomial.map K.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) fun j => ?_
      fin_cases j <;> simp [hx]
    set S : Multiset ℂ := Finset.univ.val.map fun i => F i z₁ z₂ with hS
    have h_le_2444 : Multiset.card S = d := by simp [hS]
    have height_bound_prod : (Q.map ((MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂]).comp
        (MvPolynomial.map K.subtype))) = (S.map fun u => Polynomial.X - Polynomial.C u).prod := by
      ext k
      rw [Polynomial.coeff_map, hcoeff]
      by_cases hk : k ≤ d
      · rw [Multiset.prod_X_sub_C_coeff S (h_le_2444 ▸ hk), h_le_2444]
        rcases hk.lt_or_eq with hk | rfl
        · rw [ite_eq_right hk.ne, dite_eq_left hk, RingHom.comp_apply, h_loc_21616]
        · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
      · rw [ite_eq_right (by omega), dite_eq_right (by omega), map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt]
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, h_le_2444]
        omega
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map, hcomp,
      height_bound_prod, Polynomial.eval_multiset_prod]
    rw [Multiset.map_map]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨F i₀ z₁ z₂,
      Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, rfl⟩, ?_⟩)
    simp [hi₀]

end Corollaries_1
