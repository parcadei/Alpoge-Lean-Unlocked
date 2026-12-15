import P.ArithmeticFunctionFamily_M32806
import P.LocalCongruenceOfIntertwining_M38533
import P.TransferDerivationBounds_M83188

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspace.V
open ValuedFieldExtensions_6 Submodule Set UniformBounds_1
open Fintype (card)
open UniformBounds_1.FiniteFieldExtension (specializes_of_normalized_monomials bordered_matrix_identity local_congruence_of_intertwining local_number_field_estimate def_101)
theorem valuation_aeval_eq_one_map {S : Type} [CommSemiring S] (T v w : S) (q s a j r : ℕ) : (T ^ (q * s) * v ^ a) ^ j * (T ^ (q * r) * w) = T ^ (q * (s * j + r)) * (v ^ (a * j) * w) := by ring
theorem scaled_matrix_intertwining {S : Type} [CommSemiring S] (M B K : S) (q s a j r : ℕ) : (M ^ a * B ^ (q * s)) ^ j * (K * B ^ (q * r)) = B ^ (q * (s * j + r)) * (M ^ (a * j) * K) := by ring
theorem power_basis_integral_bound {d p s j r J a : ℕ} (hp : p = s * j + r) (l : (d + 2) * r ≤ p) (h : (d + 2) * s ≤ J * a) : (d + 1) * p ≤ J * (a * j) := by
  have := Nat.mul_le_mul_right j h
  subst hp
  nlinarith
theorem degree_product_le (d e l : ℕ) : (d + 2) * ((e + l * (e + 1)) * (d + 2) + 1) ≤ (e + 1) * ((d + 2) ^ 2 * (l + 1)) := Nat.le.intro (k := (d + 2) * (d + 1)) (by ring)
variable {k Ω R L σ τ κ I Λ : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [Fintype σ] [DecidableEq σ]
theorem mem_theta_addition_law_iff {D : κ → Derivation Ω R R} {m : ℕ} {g : R} : g ∈ ThetaAdditionLaw D m ↔ ∀ O, DualDerivationBasis Ω O → EtaleSolution D O m g 1 := mem_valuation_submodule_iff
theorem differential_span_of_derivation_stability {y : κ → R} {D : κ → Derivation Ω R R} (exists_valuation_comparison_family : OrthogonalTripotentDecomposition y D) {M e N : ℕ} {x : Fin M → R} {θ : R} (dyadic_quadratic_valuation_bound : PadicComplexRealization Ω y (D ·) x θ e N) (δ : τ → Derivation ℤ R R)
    (hδ : ∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) {V : Submodule Ω R} (fg : V.FG) {m : ℕ} (m0 : 0 < m) (ρ w : ℕ) : ∃ (l : ℕ) (K : ℕ → Submodule Ω R),
      ProjectiveKobayashiChain (δ ·) V K ρ ∧ ∀ i ≤ ρ, K i ≠ ⊥ ∧ (i * m + w) * (card κ + 1) ≤ m * l ∧ K i ≤ GermExpressionBound Ω (D ·) x θ (m * l) (i * m + w) := by
  have o : 1 ∈ map_aeval_eq_zero_of_ker_le Ω x := subset_span (dyadic_quadratic_valuation_bound.mem (.inl rfl))
  have tez_100 : 1 ∈ UniformBounds_1.directional_polynomial_function_condition Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => dyadic_quadratic_valuation_bound.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J blo_104 using this
    exact subset_span ⟨J, bordered_matrix_identity (D ·) (x ∘ J) (blo_104 none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (blo_104 (some b))).trans (exists_valuation_comparison_family.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := specializes_of_normalized_monomials x rfl o dyadic_quadratic_valuation_bound.top dyadic_quadratic_valuation_bound.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = (ρ + w) * (card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i + (i * m + w) * (card κ + 1) ≤ m * l := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le.intro (k := ((m + 1) * t + m * w) * (card κ + 1) + m * (3 * c * (i + t))) ?_
    ring
  refine ⟨l, fun i => (map_aeval_eq_zero_of_ker_le Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), ?_, fun i hi =>
    ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨1, def_101 o _, mul_one _⟩, mul_ne_zero (pow_ne_zero _ dyadic_quadratic_valuation_bound.ne) (pow_ne_zero _ d0)⟩, le_add_self.trans (b i hi), ?_⟩⟩
  · rintro i hi v wed_100 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v wed_100 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (def_101 tez_100 (i * m + w)))
      (local_congruence_of_intertwining o (local_number_field_estimate (UniformBounds_1.FiniteFieldExtension.pm d1 (3 * (ρ - i))) hu) (Nat.le_sub_of_add_le (b i hi)))
    rw [mul_one, ← mul_assoc] at this
    exact this
theorem cartier_operator_expansion_relation [DecidableEq τ] {p : ℕ} (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) {t : τ → Ω} {z : κ → R}
    (gen : ∀ g : R, ∃ h : (τ ⊕ κ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Sum.elim (algebraMap Ω R ∘ t) z i ^ (α i).1) {u η : R} (u0 : C u ≠ 0) (eta_pos : η ≠ 0) :
    ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, z i ^ (α i).1)) ≠ 0 := by
  by_contra! H
  obtain ⟨h, e⟩ := gen (u / η)
  refine u0 ?_
  rw [← div_mul_cancel₀ u eta_pos, e, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [mul_assoc, lin]
  refine mul_eq_zero_of_right _ (Eq.trans (congrArg C ?_) (H (∏ l, t l ^ (α (.inl l)).1) fun i => α (.inr i)))
  simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  ring
omit [DecidableEq κ] in
theorem transfer_derivation_bounds {p J b : ℕ} (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) (z : Option κ → R) {U H F : Submodule Ω R} {ρ η : R}
    (hρ : span Ω (insert 1 (range z)) ^ J * span Ω {ρ} ≤ U) (hp : (card κ + 1) * p ≤ J * b) (hη : η ∈ H) (on : ∀ g ∈ U ^ b * H, C g ∈ F) (c : Ω) (α : κ → Fin p) :
    ∀ x ∈ insert 1 (range z), C (c • (ρ ^ b * η * ∏ i, z (some i) ^ (α i).1)) * x ∈ F := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = span Ω (insert 1 (range z)) := ⟨_, rfl⟩
  have s : ∀ x ∈ insert 1 (range z), x ∈ Y := fun x h => hY ▸ subset_span h
  rw [← hY] at hρ
  have o := s 1 (.inl rfl)
  have exi_136 : ∀ S : Finset κ, ∏ i ∈ S, z (some i) ^ (α i).1 ∈ Y ^ (S.card * p) := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact def_101 o _
    | cons i S hi ih =>
      rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm]
      exact local_number_field_estimate (local_congruence_of_intertwining o (pow_mem_pow Y (s _ (.inr ⟨some i, rfl⟩)) _) (α i).2.le) ih
  intro x hx
  have a := local_congruence_of_intertwining o (local_number_field_estimate (exi_136 Finset.univ) (pow_mem_pow Y (s x hx) p)) (j := J * b) (by rwa [Finset.card_univ, ← Nat.succ_mul])
  have e := Submodule.mul_mem_mul a (pow_mem_pow _ (mem_span_singleton_self (R := Ω) ρ) b)
  rw [pow_mul, ← mul_pow] at e
  have d := on _ (smul_mem _ c (Submodule.mul_mem_mul (pow_le_pow_left' hρ b e) hη))
  rw [mul_comm, ← lin]
  convert d using 2
  rw [mul_smul_comm]
  congr 1
  ring
theorem span_products_eq_prod_span [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) (r : Λ → R) (r' : (I → Λ) → L) {G : Set Λ} (h : ∀ g : I → Λ, (∀ i, g i ∈ G) → r' g = ∏ i, ι i (r (g i))) :
    span Ω {a | ∃ g : I → Λ, (∀ i, g i ∈ G) ∧ a = r' g} = ∏ i, (span Ω (r '' G)).map (ι i).toLinearMap := by
  refine Eq.trans ?_ (ValuedSubmodule_1.RecursiveDegreeBounds.span_regular_representation_eq_prod (k := Ω) ι _)
  rw [span_eq, ValuedSubmodule_1.RecursiveDegreeBounds.exists_integral_regular_representation]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => r (g i), fun i => ⟨_, q i, rfl⟩, (e.trans (h g q)).symm⟩, fun ⟨f, q, e⟩ => ?_⟩
  choose g a1 a2 using q
  exact ⟨g, a1, e.symm.trans ((Finset.prod_congr rfl fun i _ => congrArg (ι i) (a2 i).symm).trans (h g a1).symm)⟩
variable [Algebra k L] {D : σ → Derivation k L L} {O : ValuationSubring L}
theorem exists_uniform_bound_of_small_sq_integral {m m' : ℕ} {g : L} {γ γ' : O.ValueGroup} (a : EtaleSolution D O m g γ) (e : m = m') (l : γ ≤ γ') : EtaleSolution D O m' g γ' := e ▸ a.mono l
theorem etale_solution_of_mem_span_pow_mul [Algebra Ω L] (t : τ → Ω) (o' : Over k O) (o : Over Ω O) (e a : ℕ) {S : Set L} {m : ℕ} (h : ∀ x ∈ S, EtaleSolution D O m x 1) :
    ∀ x ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * span k S ^ a, EtaleSolution D O (m * a) x 1 := fun x hx =>
  ValuedSubmodule_1.RecursiveDegreeBounds.etale_solution_span_pow t o' o e (S := (span k S ^ a : Submodule k L)) (fun _ q => exists_uniform_bound_of_small_sq_integral (pow_le_scaled_submodule (o := o') (span_le.2 h) a q) (mul_comm _ _) (one_pow _).le) x (by rwa [span_eq])
omit [Fintype τ] in
theorem cont_diff_and_polynomial_of_linear_generators [Fintype Λ] (o : Over k O) {t : τ → L} {b : Λ → L} (hb : range t ⊆ range b) {M 𝒦 B : Submodule k L} (hB : B = span k (insert 1 (range t))) {s r a q c : ℕ} (s0 : 0 < s)
    (scaled_different_family : M ≤ valuation_subspace D s (ht b O ^ ((q + 1) * s)) k o) (h_loc_19056 : 𝒦 ≤ valuation_subspace D ((r + 1) * a + 1) (ht b O ^ c) k o) {g : L}
    (val : ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ M ^ a * B ^ (q * s), EtaleSolution D O (s * a) g γ) ∨ ((∀ g ∈ M ^ a * B ^ (q * s), EtaleSolution D O (s * a) g (O.valuation β ^ s)) ∧
      ∀ η ∈ 𝒦 * B ^ (q * r), EtaleSolution D O ((r + 1) * a + 1) η (O.valuation β ^ (r + 1))) → EtaleSolution D O (a + 1) g (O.valuation β)) : EtaleSolution D O (a + 1) g (ht b O ^ ((q + 1) * (a + 1))) := by
  obtain ⟨β, -, h_ne_zero_720, hβ⟩ := exists_valuation_eq_height b O
  have h1 := one_le_height b O
  have integral_mem_local_ring : B ≤ valuation_subspace D 0 (ht b O) k o := hB.le.trans (span_le.2 (by
    rintro _ (rfl | q)
    · exact vanishing_of_opposite_linear_forms.2 ((map_one _).trans_le h1)
    · obtain ⟨x, rfl⟩ := hb q
      exact vanishing_of_opposite_linear_forms.2 (log_height_le_of_comparison b O x)))
  have aG := mul_le_valuation_subspace (pow_le_scaled_submodule scaled_different_family a) (pow_le_scaled_submodule integral_mem_local_ring (q * s))
  have aH := mul_le_valuation_subspace h_loc_19056 (pow_le_scaled_submodule integral_mem_local_ring (q * r))
  generalize ht b O = h at aG aH h1 hβ ⊢
  have wed_100 : O.valuation (β ^ ((q + 1) * (a + 1))) = h ^ ((q + 1) * (a + 1)) := by rw [map_pow, hβ]
  refine exists_uniform_bound_of_small_sq_integral (val _ (pow_ne_zero _ h_ne_zero_720) ?_) rfl wed_100.le
  rw [wed_100]
  rcases h1.eq_or_lt with rfl | u
  · exact .inr ⟨fun g x => exists_uniform_bound_of_small_sq_integral (aG x) (by ring) (by simp), fun g x => exists_uniform_bound_of_small_sq_integral (aH x) (by ring) (by simp)⟩
  · refine .inl ⟨_, ?_, fun g x => exists_uniform_bound_of_small_sq_integral (aG x) (by ring) le_rfl⟩
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ u (by nlinarith)
end UniformPoints_1.FilteredSubspace.V
