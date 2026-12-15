module
public import P.EffectiveFormBoundMono_M52443
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

namespace PolynomialDecomposition

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem exists_uniform_clearing_exponent [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (h_exists_135 : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using h_exists_135
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem mul_mem_radical_of_mul_mem {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem localization_ideal_certificate {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have ring_hom_ext_of_surjective_mod : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) ring_hom_ext_of_surjective_mod
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have blo_104 : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ blo_104

private theorem is_weighted_homogeneous_pderiv {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem jacobian_det_weighted_homogeneous {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have eva_108 : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (is_weighted_homogeneous_pderiv (hq (τ i)) (v i)).2 (eva_108 i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (is_weighted_homogeneous_pderiv (hq (τ i)) (v i)).1

private def bounded_coefficient_code [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem exponent_le_total_degree_1 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem nat_abs_coeff_le_of_unit_torus_bound {d : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem inj_on_bounded_coefficient_code [Fintype σ] (d : ℕ) : Set.InjOn (bounded_coefficient_code (σ := σ) d) {p | Bounded_1 d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases h_le_3771 : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (h_le_3771 i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (h_le_3771 i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [bounded_coefficient_code, hm, Fin.mk.injEq] at h
    have h1 := nat_abs_coeff_le_of_unit_torus_bound hp m
    have h2 := nat_abs_coeff_le_of_unit_torus_bound hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at h_le_3771
    obtain ⟨i, hi⟩ := h_le_3771
    have hz : ∀ r : MvPolynomial σ ℤ, Bounded_1 d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := exponent_le_total_degree_1 (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem pow_self_le_prime_power_window (hG : Num_100 G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem le_of_le_one_of_le_sq (hG : Num_100 G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_self_le_prime_power_window hG le_rfl))

private theorem le_window_of_le_pow (hG : Num_100 G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (pow_self_le_prime_power_window hG le_rfl))

private theorem prime_window_double_bound (hG : Num_100 G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (pow_self_le_prime_power_window hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact le_window_of_le_pow hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem linear_le_prime_power_window_1 (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem five_factor_product_le_window (hG : Num_100 G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine le_window_of_le_pow hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem effective_form_bound_mono {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded_1 g p) : Bounded_1 g' p := (bombieri_lang_height_conjecture_holds_1 σ σ g g' p p).1 h hp
private theorem bounded_neg {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p) : Bounded_1 g (-p) := (bombieri_lang_height_conjecture_holds_1 σ σ g g p p).2.2.2.2.1 hp
private theorem bounded_add_2 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 g q) : Bounded_1 (g + 1) (p + q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (hq : Bounded_1 g' q) : Bounded_1 (g + g') (p * q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i
private theorem bounded_int_const {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm
private theorem bounded_pderiv_3 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p) (i : σ) : Bounded_1 (2 * g) (pderiv i p) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem bounded_rename_of_le {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : Bounded_1 g p) : Bounded_1 g (rename f p) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem bounded_det_2 {g : ℕ} [Fintype τ] [DecidableEq τ] (InvolutionPreservingRepresentation : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded_1 g (InvolutionPreservingRepresentation i j)) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) InvolutionPreservingRepresentation.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 InvolutionPreservingRepresentation h


end PolynomialDecomposition

open PolynomialDecomposition

variable {g M : ℕ}
theorem polynomial_level_family_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B A S : ℕ} (hP : WeightedGeneratorSizeBound P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (h_le_13 : G^[3] A ≤ S)
    (hlo_168 : polynomial_level_condition g M)
    (f : Fin B → MvPolynomial P.sta_100 ℤ)
    (hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.weighted_norm_mul_le e)
    (h_exists_135 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (h_le_6269 : ∀ f, Bounded_1 B (W f)) (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    (h_loc_20842 : ∀ E, Bounded_1 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n))
    (h_le_3899 : ∀ k, Bounded_1 B (ch k))
    (h_loc_9690 : ∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g))
    (h_loc_17854 : ∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2))
    (h_le_8577 : ∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g))
 :
    ∃ (m : ℕ) (exists_chart_for_parameter_fiber : Fin m → Fin r × Frame g M × (Fin g → Der_100 g M))
      (eqn : ∀ α, frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 → MvPolynomial P.sta_100 ℤ) (Δ : Fin m → MvPolynomial P.sta_100 ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.valuation_approximation_of_dedekind) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
      (∀ α, (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.valuation_approximation_of_dedekind, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (exists_chart_for_parameter_fiber α).2.1 ∉ P.valuation_approximation_of_dedekind ∧ D (exists_chart_for_parameter_fiber α).2.2 ∉ P.valuation_approximation_of_dedekind ∧
        C (A ! : ℤ) * (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.sta_100 ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ Bounded_1 S Δ' ∧
        (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have h_le_5461 : 3 ≤ B := by have := hP.level; have := hlo_168.1; have := hlo_168.2.1; omega
  have hIs : Fintype.card P.sta_100 ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.sta_100 ≤ B := hIs.trans hsB
  have h_loc_13642 : Fintype.card (Der_100 g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have exists_strip_exp_power : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.iterate_le_size_add_mul h le_rfl
  have h_loc_20854 : B ≤ A := (exists_strip_exp_power (Nat.zero_le 7)).trans hBA
  have h_le_6905 : A ≤ S := (hG.le_iterate_of_growth 3 A).trans h_le_13
  have h_le_2382 : G^[7] B ≤ S := hBA.trans h_le_6905
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.valuation_approximation_of_dedekind, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := exists_uniform_clearing_exponent P.valuation_approximation_of_dedekind f (B !) h_exists_135
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial h_loc_20854
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have h_loc_19446 : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have h_loc_9847 : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have h_loc_9747 : ∀ k, rep (rep k) = rep k := fun k => h_loc_9847 _ _ (h_loc_19446 k)
  let minor : ∀ fr : Frame g M, (frame_monomial_indices P fr → Fin B) → MvPolynomial P.sta_100 ℤ := fun fr complexity_select_option =>
    (Matrix.of fun i j : frame_monomial_indices P fr => pderiv (j : P.sta_100) (f (complexity_select_option i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → Der_100 g M),
      (frame_monomial_indices P t.2.1 → Fin B) × MvPolynomial P.sta_100 ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.valuation_approximation_of_dedekind ∧ D x.1.2.2 ∉ P.valuation_approximation_of_dedekind ∧ Bounded_1 (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.sta_100 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → Der_100 g M) ×
    (P.sta_100 → Option (Fin B)) × ((P.sta_100 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (bounded_coefficient_code B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ frame_monomial_indices P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, bounded_coefficient_code (G^[2] B) x.1.2.2)
  have h_le_2274 : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, complexity_select_option, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, h_arg_816, h'⟩, hx'⟩ he
    have lie_bracket_eq_zero_of_ne : (bounded_coefficient_code B (ch k), fr, E, _, bounded_coefficient_code (G^[2] B) h) = (bounded_coefficient_code B (ch k'), fr', E', _, bounded_coefficient_code (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at lie_bracket_eq_zero_of_ne
    obtain ⟨h1, h2, h3, h4, h5⟩ := lie_bracket_eq_zero_of_ne
    subst h2 h3
    have hk : ch k = ch k' := inj_on_bounded_coefficient_code B (h_le_3899 k) (h_le_3899 k') h1
    have h_le_515 : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := h_loc_9847 _ _    hk
      _ = k' := hx'.1
    subst h_le_515
    have hh : h = h' := inj_on_bounded_coefficient_code _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : complexity_select_option = h_arg_816 := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let ist_101 : Fintype ((P.sta_100 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let ite_101 : Fintype (Frame g M) := inferInstance
  let ite_102 : Fintype (Fin g → Der_100 g M) := inferInstance
  let fou_104 : Fintype (P.sta_100 → Option (Fin B)) := inferInstance
  let iterate_five_apply : Fintype ((P.sta_100 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc h_le_2274
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have h_le_4943 : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.thousand_le_majorant B).trans (exists_strip_exp_power (by norm_num)))
  have h_le_2615 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (exists_strip_exp_power (i := 1) (by norm_num))
  have h_le_2308 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (exists_strip_exp_power (i := 2) (by norm_num))
  have h_le_2447 : Nat.card P.sta_100 = Fintype.card P.sta_100 := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.sta_100 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_le_2447]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h_le_2308 (prime_window_double_bound hG hIB)
  have nor_101 : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (upper_triangular_indices g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := Der_100 g M),
      Nat.card_eq_fintype_card (α := upper_triangular_indices g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := le_of_le_one_of_le_sq hG (by nlinarith)
    refine h_le_2308 ((le_window_of_le_pow hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → Der_100 g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Der_100 g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact h_le_2615 (le_window_of_le_pow hG (by omega) (by omega) le_rfl)
  have hlo_110 : Nat.card (P.sta_100 → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, h_le_2447, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact h_le_2615 (le_window_of_le_pow hG (by omega) (by omega) le_rfl)
  have h_loc_9592 : Nat.card ((P.sta_100 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_le_2447]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact prime_window_double_bound hG (hIB.trans (exists_strip_exp_power (Nat.zero_le 2)))
  have h_loc_9908 : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc h_le_2274).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact five_factor_product_le_window hG h_le_4943 hc1 nor_101 hc3 hlo_110 h_loc_9592
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let exists_chart_for_parameter_fiber : Fin m → Fin r × Frame g M × (Fin g → Der_100 g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 → MvPolynomial P.sta_100 ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.sta_100 ℤ := fun α => ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1 *
    minor (exists_chart_for_parameter_fiber α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.sta_100 ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.sta_100 ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have h_loc_18097 : ∀ α, Bounded_1 (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have stable_subspace_of_commuting_span := bounded_det_2 (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 =>
      pderiv (j : P.sta_100) (f ((eq.symm α).1.2.1 i))) fun i j => bounded_pderiv_3 (hf _).2.1 _
    have h1 := mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (h_le_3899 (exists_chart_for_parameter_fiber α).1) (h_loc_20842 (exists_chart_for_parameter_fiber α).2.2))
      (h_le_6269 (exists_chart_for_parameter_fiber α).2.1)) stable_subspace_of_commuting_span) (eq.symm α).2.2.2.2.1
    refine effective_form_bound_mono ?_ h1
    have h_loc_18716 : B + B + B + Fintype.card (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1) *
        (2 * B + Fintype.card (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.weight_lt_of_boundary_bound B).le)
      refine le_window_of_le_pow hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := le_of_le_one_of_le_sq hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right h_loc_18716 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := exists_strip_exp_power (by norm_num)
  refine ⟨m, exists_chart_for_parameter_fiber, eqn, Δ, h_loc_9908.trans ((exists_strip_exp_power (by norm_num)).trans h_le_2382), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨common_divisor_coordinates, h_le_7546⟩ := (eq.symm α).2.2.2.2.2.1
    choose lie_generators_eq_smul hef using fun j => (hf j).2.2
    obtain ⟨mollify_support_and_fderiv, hdm⟩ := jacobian_det_weighted_homogeneous (w := P.weighted_norm_mul_le)
      (fun j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => (j : P.sta_100)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => lie_generators_eq_smul ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + matrix_size_bound_3 g + mollify_support_and_fderiv + common_divisor_coordinates), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((h_le_8577 _).mul (h_loc_17854 _)).mul (h_loc_9690 _)).mul hdm |>.mul h_le_7546)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1 *
        minor (exists_chart_for_parameter_fiber α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (exists_chart_for_parameter_fiber α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.sta_100 ℤ := Sum.elim f Δ'
    let complex_line_coefficient : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.sta_100) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have abv_100 : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have h_loc_13110 : B ≤ G^[6] B := exists_strip_exp_power (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.sta_100) ℤ) ∈ Ideal.span (Set.range complex_line_coefficient) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.sta_100) (Option (Fin B ⊕ Fin m)) complex_line_coefficient ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have matrix_submodule_bound : B ≤ G^[5] B := exists_strip_exp_power (Nat.zero_le 5)
        rw [← abv_100]
        refine le_of_le_one_of_le_sq hG (le_trans ?_ (linear_le_prime_power_window_1 _))
        omega
      · intro o
        cases o with
        | none =>
          have valuation_polynomial_data : Bounded_1 (B + B + B) u := mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (h_le_3899 k) (h_loc_20842 E)) (h_le_6269 fr)
          have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (none : Option P.sta_100)) (bounded_rename_of_le some valuation_polynomial_data)
          have h2 : Bounded_1 (1 + (B + B + B)) (1 : MvPolynomial (Option P.sta_100) ℤ) := by
            rw [← C_1]; exact bounded_int_const 1 (by simp [Nat.one_le_two_pow])
          have h3 := bounded_add_2 h2 (bounded_neg h1)
          show Bounded_1 _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := le_of_le_one_of_le_sq hG (by have := linear_le_prime_power_window_1 B; omega)
          exact effective_form_bound_mono (hB1.trans (exists_strip_exp_power (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact bounded_rename_of_le some (effective_form_bound_mono h_loc_13110 (hf j).2.1)
          | inr α => exact bounded_rename_of_le some (effective_form_bound_mono (exists_strip_exp_power (by norm_num)) (h_loc_18097 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.sta_100 → ℂ := fun i => x (some i)
        have h_loc_25116 : ∀ p : MvPolynomial P.sta_100 ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.valuation_approximation_of_dedekind, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := h_exists_135 F hF
          have exists_det_difference_representation : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [complex_line_coefficient, Option.elim, q, Sum.elim_inl, h_loc_25116] at this
            exact this
          have h1 := exists_det_difference_representation ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have eva_108 : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (complex_line_coefficient none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [complex_line_coefficient, Option.elim, map_sub, map_one, map_mul, aeval_X, h_loc_25116, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', complexity_select_option, h, hW', hD', hne', hb, hhom, hlo_136, stable_subspace_of_commuting_span⟩ := weighted_generator_family_estimate hG hT hP hsB
          hlo_168 f hf h_exists_135 hc W hW h_le_6269 D hD h_loc_20842 ch hch h_le_3899 h_loc_9690 h_loc_17854 h_le_8577 x' hx' eva_108
        let y : Idx := ⟨⟨(rep k', fr', E'), complexity_select_option, h⟩, h_loc_9747 k', hW', hD', hb, hhom, hlo_136⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [complex_line_coefficient, Option.elim, q, Sum.elim_inr, h_loc_25116] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have com_102 : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' complexity_select_option * h := by
          simp only [Δ', exists_chart_for_parameter_fiber]
          rw [hy]
        rw [com_102, h_loc_19446] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' complexity_select_option * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' complexity_select_option) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' stable_subspace_of_commuting_span hz
    have h_loc_1568 := localization_ideal_certificate q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.sta_100 ℤ)
          (C (n : ℤ) : MvPolynomial P.sta_100 ℤ)) (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := mul_mem_radical_of_mul_mem hJK h_loc_1568
    obtain ⟨q0, tan_101⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [tan_101]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial h_le_6905) _⟩, rfl,
      effective_form_bound_mono ((exists_strip_exp_power (by norm_num)).trans h_le_2382) (h_loc_18097 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1 *
        minor (exists_chart_for_parameter_fiber α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end w_arith.AbelianHeights_1.PolynomialRelations_11
