import Mathlib

namespace SchemeGeometry_7

theorem derivation_mem_of_span_1 {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (h_loc_5913 : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := h_loc_5913 hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def relative_ideal_transform_1 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem relative_transform_eq_sup_span (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    relative_ideal_transform_1 k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem ideal_le_enlargement (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ relative_ideal_transform_1 k J := by
  rw [relative_transform_eq_sup_span]
  exact le_sup_left

theorem derivation_mem_differential_ideal_1 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ relative_ideal_transform_1 k J := by
  rw [relative_transform_eq_sup_span]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem derivative_ideal_le_iff (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    relative_ideal_transform_1 k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [relative_transform_eq_sup_span, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem relative_ideal_transform_monotone (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (relative_ideal_transform_1 k : Ideal S → Ideal S) := by
  intro I J h
  rw [derivative_ideal_le_iff]
  exact ⟨h.trans (ideal_le_enlargement k J), fun D x hx => derivation_mem_differential_ideal_1 k J D (h hx)⟩

theorem relative_transform_mono (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : relative_ideal_transform_1 k I ≤ relative_ideal_transform_1 k J :=
  relative_ideal_transform_monotone k h

theorem relative_ideal_transform_top (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    relative_ideal_transform_1 k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (ideal_le_enlargement k ⊤)

theorem relative_transform_bot (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    relative_ideal_transform_1 k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [derivative_ideal_le_iff]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem relative_ideal_transform_sup (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : relative_ideal_transform_1 k (I ⊔ J) = relative_ideal_transform_1 k I ⊔ relative_ideal_transform_1 k J := by
  refine le_antisymm ?_ (sup_le (relative_ideal_transform_monotone k le_sup_left) (relative_ideal_transform_monotone k le_sup_right))
  rw [derivative_ideal_le_iff]
  refine ⟨sup_le_sup (ideal_le_enlargement k I) (ideal_le_enlargement k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (derivation_mem_differential_ideal_1 k I D hy))
    (Submodule.mem_sup_right (derivation_mem_differential_ideal_1 k J D hz))

theorem relative_transform_sup_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    relative_ideal_transform_1 k (⨆ i, J i) ≤ ⨆ i, relative_ideal_transform_1 k (J i) := by
  have hlo_136 : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, relative_ideal_transform_1 k (J i) :=
    iSup_le fun i => (ideal_le_enlargement k (J i)).trans (le_iSup (fun j => relative_ideal_transform_1 k (J j)) i)
  rw [derivative_ideal_le_iff]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [hlo_136] at hx
  refine derivation_mem_of_span_1 D ?_ ?_ hx
  · rw [← hlo_136]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => relative_ideal_transform_1 k (J j)) i
      (derivation_mem_differential_ideal_1 k (J i) D hi')

theorem relative_ideal_transform_span (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    relative_ideal_transform_1 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivative_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine derivation_mem_of_span_1 D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (ideal_le_enlargement k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact derivation_mem_differential_ideal_1 k _ D (Ideal.subset_span hg)

private theorem derivation_mem_of_span {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_arg_6664 : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ h_arg_6664, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (h_mem_2477 : D ∈ Submodule.span S h_arg_6664) : ∀ x ∈ J, D x ∈ K := by
  induction h_mem_2477 using Submodule.span_induction with
  | mem D' hD' => exact h D' hD'
  | zero =>
      intro x _
      simp
  | add D1 D2 _ _ ih1 ih2 =>
      intro x hx
      simpa using Submodule.add_mem K (ih1 x hx) (ih2 x hx)
  | smul a D1 _ ih =>
      intro x hx
      have h2 : (a • D1) x = a * D1 x := by simp
      rw [h2]
      exact Ideal.mul_mem_left K a (ih x hx)

theorem relative_ideal_transform_of_spanning_derivations (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_arg_6664 : Set (Derivation k S S))
    (hD : Submodule.span S h_arg_6664 = ⊤) (J : Ideal S) :
    relative_ideal_transform_1 k J = J ⊔ Ideal.span {x : S | ∃ D ∈ h_arg_6664, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivative_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine derivation_mem_of_span h_arg_6664 J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (ideal_le_enlargement k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact derivation_mem_differential_ideal_1 k J D hy

theorem relative_transform_span_of_spanning_derivations (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_arg_6664 : Set (Derivation k S S))
    (hD : Submodule.span S h_arg_6664 = ⊤) (G : Set S) :
    relative_ideal_transform_1 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_arg_6664, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S h_arg_6664 →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_arg_6664, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D h_mem_2477
    induction h_mem_2477 using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine derivation_mem_of_span_1 D' le_sup_left ?_ hy
        intro g hg
        exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', g, hg, rfl⟩)
    | zero =>
        intro y _
        exact Submodule.zero_mem _
    | add D1 D2 _ _ ih1 ih2 =>
        intro y hy
        exact Submodule.add_mem _ (ih1 y hy) (ih2 y hy)
    | smul a D1 _ ih1 =>
        intro y hy
        exact Ideal.mul_mem_left _ a (ih1 y hy)
  refine le_antisymm ?_ ?_
  · rw [derivative_ideal_le_iff]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (ideal_le_enlargement k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact derivation_mem_differential_ideal_1 k _ D (Ideal.subset_span hg)

theorem relative_transform_mul_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    relative_ideal_transform_1 k (I * J) ≤ I * relative_ideal_transform_1 k J ⊔ J * relative_ideal_transform_1 k I := by
  rw [derivative_ideal_le_iff]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (ideal_le_enlargement k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (derivation_mem_differential_ideal_1 k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (derivation_mem_differential_ideal_1 k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem derivation_pow_succ_mem (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * relative_ideal_transform_1 k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := derivation_mem_differential_ideal_1 k J D hx'
      simpa using h
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hL]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul ha (derivation_mem_differential_ideal_1 k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * relative_ideal_transform_1 k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * relative_ideal_transform_1 k J) = J ^ (n + 1) * relative_ideal_transform_1 k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem relative_transform_pow_succ_le_1 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : relative_ideal_transform_1 k (J ^ (n + 1)) ≤ J ^ n * relative_ideal_transform_1 k J := by
  rw [derivative_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (ideal_le_enlargement k J hb)
  · intro D x hx
    exact derivation_pow_succ_mem k J D n x hx

private theorem derivation_mem_pow_of_mem_succ_1 {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        simp only [Derivation.leibniz, smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have hb' : D a * b ∈ J ^ n * J := Ideal.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at hb'
        rw [mul_comm b (D a)]
        exact hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem relative_transform_pow_succ_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : relative_ideal_transform_1 k (J ^ (n + 1)) ≤ J ^ n := by
  rw [derivative_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact derivation_mem_pow_of_mem_succ_1 J D n x hx

private theorem ideal_pow_succ_le {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem relative_transform_pow_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : relative_ideal_transform_1 k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : relative_ideal_transform_1 k (J ^ (m + 1)) ≤ J ^ m := by
      rw [derivative_ideal_le_iff]
      exact ⟨ideal_pow_succ_le J m,
        fun D x hx => derivation_mem_pow_of_mem_succ_1 J D m x hx⟩
    exact key

theorem relative_transform_le_pow_pred (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : relative_ideal_transform_1 k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : relative_ideal_transform_1 k I ≤ P ^ m :=
        (relative_ideal_transform_monotone k h).trans (relative_transform_pow_succ_le k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem dual_differential_mem_relative_transform (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ relative_ideal_transform_1 k J := by
  have h := derivation_mem_differential_ideal_1 k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem relative_transform_eq_sup_dual_differentials (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    relative_ideal_transform_1 k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivative_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (ideal_le_enlargement k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact derivation_mem_differential_ideal_1 k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem relative_transform_le_iff (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    relative_ideal_transform_1 k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [derivative_ideal_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def iterate_ideal_operation (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => relative_ideal_transform_1 k (iterate_ideal_operation k r J)

theorem iterate_ideal_zero (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : iterate_ideal_operation k 0 J = J := rfl

theorem iterate_ideal_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    iterate_ideal_operation k (r + 1) J = relative_ideal_transform_1 k (iterate_ideal_operation k r J) := rfl

theorem iterate_ideal_one (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : iterate_ideal_operation k 1 J = relative_ideal_transform_1 k J := rfl

theorem iterate_ideal_add (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    iterate_ideal_operation k (r + s) J = iterate_ideal_operation k r (iterate_ideal_operation k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, iterate_ideal_zero]
  | succ r ih => rw [Nat.succ_add, iterate_ideal_succ, iterate_ideal_succ, ih]

theorem le_iterate_ideal_operation (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ iterate_ideal_operation k r J := by
  induction r with
  | zero => exact (iterate_ideal_zero k J).ge
  | succ r ih =>
      rw [iterate_ideal_succ]
      exact ih.trans (ideal_le_enlargement k _)

theorem iterate_ideal_operation_monotone (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (iterate_ideal_operation k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [iterate_ideal_zero, iterate_ideal_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [iterate_ideal_succ, iterate_ideal_succ]
      exact relative_ideal_transform_monotone k (ih h)

theorem iterate_ideal_operation_le_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : iterate_ideal_operation k r J ≤ iterate_ideal_operation k (r + 1) J := by
  rw [iterate_ideal_succ]
  exact ideal_le_enlargement k _

theorem iterate_ideal_mono (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    iterate_ideal_operation k r J ≤ iterate_ideal_operation k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, iterate_ideal_add]
  exact le_iterate_ideal_operation k d _

theorem iterate_ideal_operation_pow_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : iterate_ideal_operation k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_succ]
      have h1 : relative_ideal_transform_1 k (iterate_ideal_operation k r (J ^ n)) ≤ relative_ideal_transform_1 k (J ^ (n - r)) :=
        relative_ideal_transform_monotone k ih
      have h2 : relative_ideal_transform_1 k (J ^ (n - r)) ≤ J ^ (n - r - 1) := relative_transform_pow_le k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem iterate_ideal_operation_le_pow (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    iterate_ideal_operation k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [iterate_ideal_zero, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [iterate_ideal_succ]
      have h1 : relative_ideal_transform_1 k (iterate_ideal_operation k r I) ≤ relative_ideal_transform_1 k (P ^ (n - r)) :=
        relative_ideal_transform_monotone k ih
      have h2 : relative_ideal_transform_1 k (P ^ (n - r)) ≤ P ^ (n - r - 1) := relative_transform_pow_le k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem ideal_le_bounded_sup {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem iterate_ideal_operation_mul_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    iterate_ideal_operation k r (I * J) ≤
      ⨆ i ≤ r, iterate_ideal_operation k i I * iterate_ideal_operation k (r - i) J := by
  induction r with
  | zero =>
      have h0 : iterate_ideal_operation k 0 (I * J)
          = iterate_ideal_operation k 0 I * iterate_ideal_operation k (0 - 0) J := rfl
      rw [h0]
      exact ideal_le_bounded_sup
        (fun j => iterate_ideal_operation k j I * iterate_ideal_operation k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have exists_square_parameter_configuration : ∀ i : ℕ, i ≤ r →
          relative_ideal_transform_1 k (iterate_ideal_operation k i I * iterate_ideal_operation k (r - i) J) ≤
            ⨆ j ≤ r + 1, iterate_ideal_operation k j I * iterate_ideal_operation k (r + 1 - j) J := by
        intro i hi
        refine le_trans (relative_transform_mul_le k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : iterate_ideal_operation k i I * relative_ideal_transform_1      k (iterate_ideal_operation k (r - i) J)
              = iterate_ideal_operation k i I * iterate_ideal_operation          k (r + 1 - i) J := by
            rw [h1, iterate_ideal_succ]
          rw [h2]
          exact ideal_le_bounded_sup
            (fun j => iterate_ideal_operation k j I * iterate_ideal_operation    k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : iterate_ideal_operation k (r - i) J * relative_ideal_transform_1  k (iterate_ideal_operation k i I)
              = iterate_ideal_operation k (i + 1) I * iterate_ideal_operation      k (r + 1 - (i + 1)) J := by
            rw [h3, iterate_ideal_succ, mul_comm]
          rw [h4]
          exact ideal_le_bounded_sup
            (fun j => iterate_ideal_operation k j I * iterate_ideal_operation      k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have h_loc_3471 : relative_ideal_transform_1 k (iterate_ideal_operation k r (I * J)) ≤
          ⨆ j ≤ r + 1, iterate_ideal_operation k j I * iterate_ideal_operation k (r + 1 - j) J := by
        refine le_trans (relative_ideal_transform_monotone k ih) ?_
        refine le_trans (relative_transform_sup_le k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (relative_transform_sup_le k _) ?_
        exact iSup_le fun hi => exists_square_parameter_configuration i hi
      rw [iterate_ideal_succ]
      exact h_loc_3471

end SchemeGeometry_7
