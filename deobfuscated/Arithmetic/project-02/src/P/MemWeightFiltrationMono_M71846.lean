import P.WeightedNormMulLe_M80082

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace is_squarefree_specialization

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def constant_arity_term (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem constant_arity_term_injective : Function.Injective (constant_arity_term : ι → RelationTerm (fun _ : ι => 2)) := fun l l' h => by
  simpa [constant_arity_term] using congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.1) h

theorem integer_polynomial_hom_ext_1 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω γ ≤ weight_filtration_1 p (fun _ : ι => 2) (padic_matrix_set_transform p) ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_zero_1 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : NormalizedMomentBounds p 2 ι) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω γ := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [finrank_adjoin_le_card_of_galois_labels] using h

theorem fin_prod_mem_weight_filtration_mul {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → NormalizedMomentBounds p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (c s)) : ∏ s ∈ S, f s ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mul_mem_weight_filtration_add_2 (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem symbol_constant_coeff_eq_rename (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename constant_arity_term (map (Int.castRingHom (padic_matrix_set_transform p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := NormalizedMomentBounds p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (exists_universal_support_polynomial p (fun _ : ι => 2) (padic_matrix_set_transform p))) =
      (rename constant_arity_term : MvPolynomial ι (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] NormalizedMomentBounds p 2 ι).toRingHom.comp (map (Int.castRingHom (padic_matrix_set_transform p))) :=
    integer_polynomial_hom_ext_1 fun l => by simp [exists_universal_support_polynomial, constant_arity_term, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem symbol_constant_coeff_pow (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = padic_polynomial_hom p 2 g := by
  have : CharP (NormalizedMomentBounds p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (padic_matrix_set_transform p)) p
  have h : (frobenius (NormalizedMomentBounds p 2 ι) p).comp
      ((rename constant_arity_term : MvPolynomial ι (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] NormalizedMomentBounds p 2 ι).toRingHom.comp (map (Int.castRingHom (padic_matrix_set_transform p)))) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (padic_matrix_set_transform p)).toRingHom.comp (map (Int.castRingHom (padic_matrix_set_transform p))) :=
    integer_polynomial_hom_ext_1 fun l => by simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, constant_arity_term, frobenius_def]
  rw [symbol_constant_coeff_eq_rename]
  simpa [frobenius_def, padic_polynomial_hom] using RingHom.congr_fun h g

theorem weight_map_constant_arity (ω : ι → ℝ) (d : ι →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.mapDomain constant_arity_term d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [exists_monic_division_degree_bound, constant_arity_term, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem symbol_constant_coeff_mem_filtration (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (c / p) := by
  classical
  rw [symbol_constant_coeff_eq_rename]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [support_rename_of_injective constant_arity_term_injective] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [weight_map_constant_arity]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem symbol_constant_coeff_mem_unit_filtration (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (2 / p) := by
  refine symbol_constant_coeff_mem_filtration 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem symbol_mem_weight_filtration (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (fun l => (w l : ℝ)) (m / p) := by
  refine symbol_constant_coeff_mem_filtration _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section polynomial_direction_condition_1
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def moment_filtration (t : ℕ) : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (padic_matrix_set_transform p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_filtration_1 p _ _ 1 (t * D) ⊓ weight_filtration_1 p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def polynomial_weight_submodule (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (padic_matrix_set_transform p) (NormalizedMomentBounds p 2 ι) :=
  associated_submodule_2 p (padic_matrix_set_transform p) 2 D (fun i => symbol p 2 (ρ i)) * weight_filtration_1 p _ _ 1 c
end polynomial_direction_condition_1

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem generators_le_first_piece : filtered_moments p w g m o D E V ≤ moment_filtration p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem one_mem_moment_submodule : (1 : NormalizedMomentBounds p 2 ι) ∈ moment_filtration p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨one_mem_weight_filtration_zero_1 (by simp), one_mem_weight_filtration_zero_1 (by simp)⟩, by simp⟩

theorem filtered_piece_mul_le (i j : ℕ) :
    moment_filtration p w g m o D E V i * moment_filtration p w g m o D E V j ≤ moment_filtration p w g m o D E V (i + j) := by
  simp only [moment_filtration, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨h_mem_1130, h_mem_728⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact mem_weight_filtration_mono_2 (le_of_eq (by push_cast; ring)) (mul_mem_weight_filtration_add_2 hq₁ h_mem_1130)
    · refine mem_weight_filtration_mono_2 (le_of_eq ?_) (mul_mem_weight_filtration_add_2 hq₂ h_mem_728)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem filtered_piece_le_weight (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    moment_filtration p w g m o D E V t ≤ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := fin_prod_mem_weight_filtration_mul (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => pow_mem_weight_filtration_4 (symbol_constant_coeff_mem_unit_filtration (g s) (hg s)) (a s)
  refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem mul_mem_polynomial_weight_submodule {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : NormalizedMomentBounds p 2 ι} (hr : r ∈ polynomial_weight_submodule p D ρ c)
    (hq : q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 d) : r * q ∈ polynomial_weight_submodule p D ρ (c + d) := by
  have : polynomial_weight_submodule p D ρ c * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 d ≤ polynomial_weight_submodule p D ρ (c + d) := by
    rw [polynomial_weight_submodule, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_weight_filtration_add_2 hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem polynomial_weight_submodule_mono {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : polynomial_weight_submodule p D ρ c ≤ polynomial_weight_submodule p D ρ c' :=
  mul_le_mul' le_rfl (mem_weight_filtration_mono_2 h)

theorem weight_submodule_le_witt_span {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    polynomial_weight_submodule p D ρ c ≤ witt_coordinate_span_1 p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (mem_weight_filtration_mono_2 (by exact_mod_cast hk)))) (mem_weight_filtration_mono_2 hc)

theorem pow_mem_witt_evaluation_submodule (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : NormalizedMomentBounds p 2 ι}
    (hx : x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D) (hx' : x ∈ filtered_moments p w g m o D E V ⊔ witt_coordinate_span_1 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ moment_filtration p w g m o D E V t ⊔ polynomial_weight_submodule p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using one_mem_moment_submodule)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ polynomial_weight_submodule p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ moment_filtration p w g m o D E V (t + 1) := filtered_piece_mul_le t 1 (Submodule.mul_mem_mul hn (generators_le_first_piece hy))
    have h₂ : z * n ∈ polynomial_weight_submodule p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      polynomial_weight_submodule_mono (by push_cast; nlinarith) (mul_mem_polynomial_weight_submodule hz' (filtered_piece_le_weight hg t hn))
    have h₃ : r * x ∈ polynomial_weight_submodule p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      polynomial_weight_submodule_mono (by push_cast; nlinarith) (mul_mem_polynomial_weight_submodule hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem weighted_homogeneous_degree_estimate {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (h_arg_5617 : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    moment_filtration p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (padic_matrix_set_transform p) {padic_polynomial_hom p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have height_ratio_le : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := h_arg_5617 ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast height_ratio_le s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (fin_prod_mem_weight_filtration_mul Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => pow_mem_weight_filtration_4 (symbol_constant_coeff_mem_unit_filtration (g s) (hg s).1) _) hq₁)
    have rea_104 : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => rea_104 s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have differential_condition : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (fin_prod_mem_weight_filtration_mul Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => pow_mem_weight_filtration_4 (symbol_mem_weight_filtration w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [height_ratio_le s]
        ring
      rw [this]
      push_cast
      ring
    have h_loc_1395 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, h_loc_1395]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have ten_101 : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        padic_polynomial_hom p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← symbol_constant_coeff_pow, ← pow_mul, ← pow_add, ← height_ratio_le s]
    have hb : padic_polynomial_hom p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, padic_polynomial_hom p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [padic_polynomial_hom, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => ten_101 s, Finset.prod_mul_distrib]
    ring

end is_squarefree_specialization

open is_squarefree_specialization in
theorem squarefree_specialization_1 : is_squarefree_specialization := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk h_arg_5617
  have hx := pow_mem_witt_evaluation_submodule (fun s => (hg s).1) hΛ hmem T
  have ten_101 : padic_polynomial_hom p 2 (Λ ^ T) * P ^ T = (padic_polynomial_hom p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [padic_polynomial_hom, map_pow]
  unfold weighted_moment_condition
  rw [ten_101]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (weighted_homogeneous_degree_estimate ho hg hE hk h_arg_5617 one_mem_moment_submodule)
  · have h_loc_18474 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (weighted_homogeneous_degree_estimate   ho hg hE hk h_arg_5617) (weight_submodule_le_witt_span h_loc_18474 hc) hx

end w_arith.Flat.LieFactorIsomorphism
