import Mathlib
import P.WeightedIrreducibilityBounds_M71291

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1

theorem sum_smul_derivation_apply_2 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem exists_derivation_coefficients_1 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have exists_det_difference_representation : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have szp_100 : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [sum_smul_derivation_apply_2, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 szp_100
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 szp_100
    | exact Module.eq_zero_of_forall_dual_eq_zero F szp_100
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ exists_det_difference_representation
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have spe_100 : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, spe_100, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def bordered_matrix_2 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def bordered_scalar_matrix {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def prepend_column_matrix {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem det_scaled_block {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (bordered_matrix_2 y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, bordered_matrix_2 y v P i.succ 0 = 0 := by intro i; simp [bordered_matrix_2]
  have hs : (bordered_matrix_2 y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [bordered_matrix_2, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [bordered_matrix_2]

theorem det_triangular_block {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (bordered_scalar_matrix q w).det = q := by
  have h0 : ∀ j : Fin n, bordered_scalar_matrix q w 0 j.succ = 0 := by intro j; simp [bordered_scalar_matrix]
  have hs : (bordered_scalar_matrix q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [bordered_scalar_matrix, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [bordered_scalar_matrix]

theorem change_matrix_mul {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    prepend_column_matrix u' c = prepend_column_matrix u c * bordered_scalar_matrix q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [prepend_column_matrix, bordered_scalar_matrix, hu]
  · simp [prepend_column_matrix, bordered_scalar_matrix]

theorem derivation_matrix_factorization {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (int_109 : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = prepend_column_matrix (fun i => D i (Z 0)) c *
      bordered_matrix_2 (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [prepend_column_matrix, bordered_matrix_2]
  · simp only [prepend_column_matrix, bordered_matrix_2, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [int_109 b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem derivation_basis_change {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have h_mem_1528 : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => exists_derivation_coefficients_1 φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (prepend_column_matrix (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s h_diff hs
    have int_109 : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self h_diff, mul_one]
    rw [derivation_matrix_factorization φ d D c hc Z s int_109, Matrix.det_mul, det_scaled_block, RingHom.map_det]
    rfl
  have lift_radius := key Y t h_mem_1528 ht
  rw [h1, Matrix.det_one] at lift_radius
  by_cases h_arg_9605 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [h_arg_9605])
    rw [hz, h_arg_9605]; simp
  · have h_loc_22130 : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self h_mem_1528, mul_one]
    have h_loc_6195 := key Y' t' h_arg_9605 ht'
    have hGK : prepend_column_matrix (fun i => D i (Y' 0)) c =
        prepend_column_matrix (fun i => D i (Y 0)) c * bordered_scalar_matrix (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply change_matrix_mul
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [h_loc_22130, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, det_triangular_block] at h_loc_6195
    rw [h_loc_6195, h_loc_22130]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * lift_radius

theorem eq_of_eval_eq (T : CompatibleLevelOperators) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra eva_108
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr eva_108
  have hl : LinearIndepOn Alg_100 id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff Alg_100).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem ideal_tuple_map_1 (T : CompatibleLevelOperators) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[Alg_100] T.R} (hP : Int_100 s g Φ) {j : ℕ} {f : T.R}
    (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.adjoint_commutator_estimate g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem quotient_mem_range_of_ideal_tuple (T : CompatibleLevelOperators) {j : ℕ} {p q : T.R} (hp : T.ideal_tuple_condition j p) (hq : T.ideal_tuple_condition j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.mem_range_iff_exists_quotient _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem ext_apply_iota (T : CompatibleLevelOperators) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [CompatibleLevelOperators.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem extension_apply_div (T : CompatibleLevelOperators) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, ext_apply_iota, ext_apply_iota]

theorem ext_alg_equiv_apply_iota (T : CompatibleLevelOperators) (Φ : T.R ≃ₐ[Alg_100] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := ext_apply_iota T _ f

theorem extend_map_div (T : CompatibleLevelOperators) (Φ : T.R ≃ₐ[Alg_100] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := extension_apply_div T _ p q

theorem homogeneous_eigenvalue (T : CompatibleLevelOperators) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : Alg_100}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.ideal_tuple_condition j f) : Ψ f = algebraMap Alg_100 T.R (a ^ j) * f := by
  apply eq_of_eval_eq T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem extension_fixes_range (T : CompatibleLevelOperators) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : Alg_100}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.mem_range_iff_exists_quotient y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have eva_108 : T.ι (algebraMap Alg_100 T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap Alg_100 T.R).injective]
    exact pow_ne_zero _ ha0
  rw [extension_apply_div, homogeneous_eigenvalue T Ψ hΨ ha hp, homogeneous_eigenvalue T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ eva_108]

theorem extend_map_coordinates (T : CompatibleLevelOperators) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[Alg_100] T.R} {a : Alg_100} (hC : T.measure_compatibility)
    (hP : Int_100 s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.compact_chart_density_gluing t) = common_zero_iff_of_span_eq T a * T.compact_chart_density_gluing t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.adjoint_commutator_estimate g s x, T.eval_smul_transform]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [extension_apply_div, extension_apply_div, extension_apply_div]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, nor_101, hc3⟩ := hC g⁻¹
  have hfix := extension_fixes_range T Ψ hΨ ha
  have h_mem_1343 : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, extension_apply_div]
    exact quotient_mem_range_of_ideal_tuple T (nor_101 j p hp) (nor_101 j q hq)
  have hvol : T.compact_chart_density_gluing t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.compact_chart_density_gluing t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (h_mem_1343 b)]
  rw [hcomp, ← hvol]
  simp only [CompatibleLevelOperators.compact_chart_density_gluing]
  rw [map_mul (T.ext Ψ), ext_apply_iota, hfix _ (RingHom.mem_range_self T.φ _),
    homogeneous_eigenvalue T Ψ hΨ ha T.denominator_ne_zero_and_spec.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem siegel_polynomial_bound : polynomial_boundedness := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.ideal_tuple_condition 1 (Φ (m.z (I b))) := fun b => ideal_tuple_map_1 T hP (m.map_zeta_ratio_inv_action _)
  have hz' : ∀ b, T.ideal_tuple_condition 1 (Φ' (m'.z (I' b))) := fun b => ideal_tuple_map_1 T hP' (m'.map_zeta_ratio_inv_action _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (quotient_mem_range_of_ideal_tuple T (m.map_zeta_ratio_inv_action (I b.succ)) (m.map_zeta_ratio_inv_action (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (quotient_mem_range_of_ideal_tuple T (m'.map_zeta_ratio_inv_action (I' b.succ)) (m'.map_zeta_ratio_inv_action (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (quotient_mem_range_of_ideal_tuple T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (quotient_mem_range_of_ideal_tuple T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (quotient_mem_range_of_ideal_tuple T (hz' 0) (hz 0))
  have blo_104 : T.ι (Φ (m.J I)) = common_zero_iff_of_span_eq T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.compact_chart_density_gluing u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [ext_alg_equiv_apply_iota, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), ext_alg_equiv_apply_iota,
      extend_map_coordinates T hC hP ha t u (fun b => by rw [hu b, ht b, extend_map_div])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      common_zero_iff_of_span_eq T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.compact_chart_density_gluing u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [ext_alg_equiv_apply_iota, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), ext_alg_equiv_apply_iota,
      extend_map_coordinates T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, extend_map_div])] at e
    rw [e]; ring
  have core := derivation_basis_change T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [blo_104, hJ']
  simp only [CompatibleLevelOperators.compact_chart_density_gluing, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (common_zero_iff_of_span_eq T a * common_zero_iff_of_span_eq T a' * T.ι T.ν * T.φ ↑T.h) * hk

end finite_scale_index.IntegralValuations
