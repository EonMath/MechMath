import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option pp.showLetValues true
set_option maxHeartbeats 0
open BigOperators Real Nat Classical Pointwise

lemma imo_2025_p4_8_2
  (M : ℕ)
  (hM_not2 : ¬(2 : ℕ) ∣ M)
  (hc_neq : ¬M.gcd (10 : ℕ) = (1 : ℕ))
  (h_neq1 : M.gcd (10 : ℕ) ≠ (1 : ℕ))
  (h_neq0 : M.gcd (10 : ℕ) ≠ (0 : ℕ))
  (h_prime : Nat.Prime (M.gcd (10 : ℕ)).minFac)
  (h_div10 : (M.gcd ((2 : ℕ) * (5 : ℕ))).minFac ∣ (2 : ℕ) * (5 : ℕ))
  (h_divM : (M.gcd (10 : ℕ)).minFac ∣ M)
  (h5 : (M.gcd (10 : ℕ)).minFac ∣ (5 : ℕ))
  (h_le : (M.gcd (10 : ℕ)).minFac ≤ (5 : ℕ)) :
  (M.gcd (10 : ℕ)).minFac = (2 : ℕ) ∨
    (M.gcd (10 : ℕ)).minFac = (3 : ℕ) ∨ (M.gcd (10 : ℕ)).minFac = (4 : ℕ) ∨ (M.gcd (10 : ℕ)).minFac = (5 : ℕ) := by
  let p : ℕ := (M.gcd (10 : ℕ)).minFac
  have h_p_div_5 : p ∣ (5 : ℕ) := h5
  have h_5_prime : Nat.Prime (5 : ℕ) := by norm_num
  have h_div_5 : ∀ d : ℕ, d ∣ (5 : ℕ) → d = (1 : ℕ) ∨ d = (5 : ℕ) := by
    intro d hd
    exact h_5_prime.eq_one_or_self_of_dvd d hd
  have h_p_eq_1_or_5 : p = (1 : ℕ) ∨ p = (5 : ℕ) := h_div_5 p h_p_div_5
  have h_p_prime : Nat.Prime p := h_prime
  have h_p_gt_1 : p > (1 : ℕ) := h_p_prime.one_lt
  have h_p_neq_1 : p ≠ (1 : ℕ) := Nat.ne_of_gt h_p_gt_1
  have h_p_eq_5 : p = (5 : ℕ) := by
    cases h_p_eq_1_or_5 with
    | inl h1 =>
      exfalso
      exact h_p_neq_1 h1
    | inr h5_eq =>
      exact h5_eq
  have h_step10 : p = (4 : ℕ) ∨ p = (5 : ℕ) := Or.inr h_p_eq_5
  have h_step11 : p = (3 : ℕ) ∨ p = (4 : ℕ) ∨ p = (5 : ℕ) := Or.inr h_step10
  have h_step12 : p = (2 : ℕ) ∨ p = (3 : ℕ) ∨ p = (4 : ℕ) ∨ p = (5 : ℕ) := Or.inr h_step11
  exact h_step12

lemma imo_2025_p4_8_3 (K m M c : ℕ) (h_M : M = (13 : ℕ) ^ K * m) (hc_m : m = (m.gcd (10 : ℕ)).minFac * c) :
  M = (m.gcd (10 : ℕ)).minFac * ((13 : ℕ) ^ K * c) := by
  let g := (m.gcd (10 : ℕ)).minFac
  have step2 : M = (13 : ℕ) ^ K * m := h_M
  have step3 : m = g * c := hc_m
  have step4 : M = (13 : ℕ) ^ K * (g * c) := Eq.trans step2 (congrArg (fun (x : ℕ) => (13 : ℕ) ^ K * x) step3)
  have step5 : ∀ x y z : ℕ, x * (y * z) = (x * y) * z := fun x y z => (Nat.mul_assoc x y z).symm
  have step6 : (13 : ℕ) ^ K * (g * c) = ((13 : ℕ) ^ K * g) * c := step5 ((13 : ℕ) ^ K) g c
  have step7 : M = ((13 : ℕ) ^ K * g) * c := Eq.trans step4 step6
  have step8 : ∀ x y : ℕ, x * y = y * x := Nat.mul_comm
  have step9 : (13 : ℕ) ^ K * g = g * (13 : ℕ) ^ K := step8 ((13 : ℕ) ^ K) g
  have step10 : M = (g * (13 : ℕ) ^ K) * c := Eq.trans step7 (congrArg (fun (x : ℕ) => x * c) step9)
  have step11 : g * ((13 : ℕ) ^ K * c) = (g * (13 : ℕ) ^ K) * c := step5 g ((13 : ℕ) ^ K) c
  have step12 : (g * (13 : ℕ) ^ K) * c = g * ((13 : ℕ) ^ K * c) := Eq.symm step11
  have step13 : M = g * ((13 : ℕ) ^ K * c) := Eq.trans step10 step12
  have step14 : M = (m.gcd (10 : ℕ)).minFac * ((13 : ℕ) ^ K * c) := step13
  exact step14

lemma imo_2025_p4_8_1 :
  ∀ (k : ℕ), ¬(3 : ℕ) ∣ (13 : ℕ) ^ k := by
  intro k
  have h1 : (13 : ℕ) % 3 = 1 := by rfl
  have h2 : (13 ^ k : ℕ) % 3 = 1 := by
    induction k with
    | zero =>
      rfl
    | succ n ih =>
      calc (13 ^ (n + 1) : ℕ) % 3
        _ = (13 ^ n * 13 : ℕ) % 3 := rfl
        _ = (13 ^ n % 3 * (13 % 3)) % 3 := by rw [Nat.mul_mod]
        _ = (1 * 1) % 3 := by rw [ih, h1]
        _ = 1 := rfl
  intro h
  obtain ⟨m, hm⟩ := h
  omega

lemma imo_2025_p4_8_0 :
  ∀ (k : ℕ), ¬(2 : ℕ) ∣ (13 : ℕ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro h
    obtain ⟨c, hc⟩ := h
    omega
  | succ n ih =>
    intro h
    apply ih
    obtain ⟨c, hc⟩ := h
    exact ⟨c - 13 ^ n * 6, by
      have h_pow : 13 ^ Nat.succ n = 13 ^ n * 13 := rfl
      rw [h_pow] at hc
      omega⟩

lemma imo_2025_p4_8
  (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 : ∀ (x : ℕ), (3 : ℕ) ≤ x.properDivisors.card → ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ), (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (step2 : ∀ (x : ℕ), Odd x → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∧ (105 : ℕ) * f x ≤ (71 : ℕ) * x)
  (step3_1 : ∀ (x : ℕ), (12 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → (12 : ℕ) * f x = (13 : ℕ) * x)
  (step3_2_1 : ∀ (x m : ℕ), x = (6 : ℕ) * m → Odd m → m.Coprime (10 : ℕ) → (3 : ℕ) ≤ x.properDivisors.card → f x = x)
  (step3_2_2 : ∀ (x k : ℕ), x = (30 : ℕ) * k → Odd k → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∧ f x = (31 : ℕ) * k)
  (step4 : ∀ (x : ℕ), Even x → ¬(4 : ℕ) ∣ x → ¬(3 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∨ f x < x ∧ ¬(3 : ℕ) ∣ f x)
  (step5 : ∀ (x : ℕ), (4 : ℕ) ∣ x → ¬(3 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → f x < x ∧ ¬(3 : ℕ) ∣ f x)
  (step6 : {n : ℕ | ∃ (a : ℕ) (m : ℕ), m.Coprime (10 : ℕ) ∧ n = (6 : ℕ) * (12 : ℕ) ^ a * m} ⊆
    {a₁ : ℕ |
      ∃ (a : ℕ → ℕ),
        (∀ (n : ℕ), (0 : ℕ) < a n) ∧
          (∀ (n : ℕ), (3 : ℕ) ≤ (a n).properDivisors.card) ∧
            (∀ (n : ℕ),
                a (n + (1 : ℕ)) =
                  ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
                      ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
                    ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!) ∧
              a₁ = a (0 : ℕ)}) :
  {a₁ : ℕ |
      ∃ (a : ℕ → ℕ),
        (∀ (n : ℕ), (0 : ℕ) < a n) ∧
          (∀ (n : ℕ), (3 : ℕ) ≤ (a n).properDivisors.card) ∧
            (∀ (n : ℕ),
                a (n + (1 : ℕ)) =
                  ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
                      ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
                    ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!) ∧
              a₁ = a (0 : ℕ)} ⊆
    {n : ℕ | ∃ (a : ℕ) (m : ℕ), m.Coprime (10 : ℕ) ∧ n = (6 : ℕ) * (12 : ℕ) ^ a * m} := by
  intro a_1 hA
  rcases hA with ⟨a, ha_pos, ha_card, ha_next, h_a_init⟩
  have ha_next_f : ∀ n, a (n + 1) = f (a n) := by
    intro n
    exact h_f ▸ ha_next n
  have h_not_odd : ∀ n, ¬ Odd (a n) := by
    intro n
    have H : ∀ b v k, a k = v → v ≤ b → ¬ Odd (a k) := by
      intro b
      induction' b with b ih
      .
        intro v k h_eq h_le
        have h_v_eq : v = 0 := by omega
        have h_pos := ha_pos k
        omega
      .
        intro v k h_eq h_le
        rcases Classical.em (v ≤ b) with h_le_b | h_gt_b
        .
          exact ih v k h_eq h_le_b
        .
          have h_v_eq : v = b + 1 := by omega
          intro hk_odd
          have h_card := ha_card k
          have h_step2 := step2 (a k) hk_odd h_card
          rcases h_step2 with ⟨h_odd_f, h_bound⟩
          have h_f_lt : f (a k) < a k := by
            by_contra h_ge
            have h_pos := ha_pos k
            nlinarith
          have ha_next_eq := ha_next_f k
          have h_next_lt : a (k + 1) < v := by
            rw [← h_eq]
            calc a (k + 1) = f (a k) := ha_next_eq
                 _ < a k := h_f_lt
          have h_odd_next : Odd (a (k + 1)) := by
            rw [ha_next_eq]
            exact h_odd_f
          have h_next_le_b : a (k + 1) ≤ b := by omega
          exact ih (a (k + 1)) (k + 1) rfl h_next_le_b h_odd_next
    exact H (a n) (a n) n rfl (le_refl (a n))
  have h_even : ∀ n, Even (a n) := by
    intro n
    exact (Nat.even_or_odd (a n)).resolve_right (h_not_odd n)
  have h_div2 : ∀ n, 2 ∣ a n := fun n => even_iff_two_dvd.mp (h_even n)
  have h_div3 : ∀ n, 3 ∣ a n := by
    intro n
    have H : ∀ b v k, a k = v → v ≤ b → 3 ∣ a k := by
      intro b
      induction' b with b ih
      .
        intro v k h_eq h_le
        have h_v_eq : v = 0 := by omega
        have h_pos := ha_pos k
        omega
      .
        intro v k h_eq h_le
        rcases Classical.em (v ≤ b) with h_le_b | h_gt_b
        .
          exact ih v k h_eq h_le_b
        .
          have h_v_eq : v = b + 1 := by omega
          by_contra hk_not3
          have hk_even := h_even k
          have h_card := ha_card k
          have h_f_lt_and_not3 : f (a k) < a k ∧ ¬ (3 ∣ f (a k)) := by
            have h_or : 4 ∣ a k ∨ ¬ (4 ∣ a k) := Classical.em (4 ∣ a k)
            rcases h_or with h4 | hn4
            .
              exact step5 (a k) h4 hk_not3 h_card
            .
              have h_step4 := step4 (a k) hk_even hn4 hk_not3 h_card
              rcases h_step4 with h_odd_f | h_lt_not3
              .
                exfalso
                have ha_next_eq := ha_next_f k
                have h_odd_next : Odd (a (k + 1)) := by
                  rw [ha_next_eq]
                  exact h_odd_f
                exact h_not_odd (k + 1) h_odd_next
              .
                exact h_lt_not3
          rcases h_f_lt_and_not3 with ⟨h_f_lt, h_f_not3⟩
          have ha_next_eq := ha_next_f k
          have h_next_lt : a (k + 1) < v := by
            rw [← h_eq]
            calc a (k + 1) = f (a k) := ha_next_eq
                 _ < a k := h_f_lt
          have h_not3_next : ¬ (3 ∣ a (k + 1)) := by
            rw [ha_next_eq]
            exact h_f_not3
          have h_next_le_b : a (k + 1) ≤ b := by omega
          have h_next_div3 : 3 ∣ a (k + 1) := ih (a (k + 1)) (k + 1) rfl h_next_le_b
          exact h_not3_next h_next_div3
    exact H (a n) (a n) n rfl (le_refl (a n))
  have h_div6 : ∀ n, 6 ∣ a n := by
    intro n
    have hd2 := h_div2 n
    have hd3 := h_div3 n
    have hm : Nat.lcm 2 3 ∣ a n := Nat.lcm_dvd hd2 hd3
    have h6 : Nat.lcm 2 3 = 6 := by decide
    rw [h6] at hm
    exact hm
  have h_factor : ∀ x, x > 0 → ∃ k y, x = 12^k * y ∧ ¬ 12 ∣ y := by
    intro x
    have H : ∀ b v, v > 0 → v ≤ b → ∃ k y, v = 12^k * y ∧ ¬ 12 ∣ y := by
      intro b
      induction' b with b ih
      .
        intro v hv h_le
        omega
      .
        intro v hv h_le
        rcases Classical.em (v ≤ b) with h_le_b | h_gt_b
        .
          exact ih v hv h_le_b
        .
          have h_v_eq : v = b + 1 := by omega
          rcases Classical.em (12 ∣ v) with h12 | hn12
          .
            rcases h12 with ⟨z, hz⟩
            have hz_pos : z > 0 := by
              by_contra hz0
              have hz_zero : z = 0 := by omega
              have h_contradiction : v = 0 := by
                calc v = 12 * z := hz
                     _ = 12 * 0 := by rw [hz_zero]
                     _ = 0 := by ring
              omega
            have hz_lt : z < v := by
              calc z = 1 * z := by ring
                   _ < 12 * z := Nat.mul_lt_mul_of_pos_right (by decide) hz_pos
                   _ = v := hz.symm
            have hz_le_b : z ≤ b := by omega
            rcases ih z hz_pos hz_le_b with ⟨k, y, eq_z, hy⟩
            use k + 1, y
            constructor
            .
              calc v = 12 * z := hz
                   _ = 12 * (12^k * y) := by rw [eq_z]
                   _ = (12 * 12^k) * y := by rw [← mul_assoc]
                   _ = (12^1 * 12^k) * y := by rw [pow_one 12]
                   _ = 12^(1 + k) * y := by rw [← pow_add]
                   _ = 12^(k + 1) * y := by rw [add_comm 1 k]
            .
              exact hy
          .
            use 0, v
            constructor
            .
              rw [pow_zero, one_mul]
            .
              exact hn12
    intro hpos
    exact H x x hpos (le_refl x)
  rcases h_factor (a 0) (ha_pos 0) with ⟨K, y, h_a0_eq, hy_not12⟩
  have h_ai : ∀ i, i ≤ K → a i = 13^i * 12^(K-i) * y := by
    intro i
    induction' i with i ih
    .
      intro h
      rw [pow_zero, one_mul, Nat.sub_zero]
      exact h_a0_eq
    .
      intro hi
      have hi_le : i ≤ K := by omega
      have h_ai_eq := ih hi_le
      have hk_sub : K - i = K - (i + 1) + 1 := by omega
      have h12_dv : 12 ∣ a i := by
        use (13^i * 12^(K - (i + 1)) * y)
        calc a i = 13^i * 12^(K - i) * y := h_ai_eq
             _ = 13^i * 12^(K - (i + 1) + 1) * y := by rw [hk_sub]
             _ = 13^i * (12^(K - (i + 1)) * 12^1) * y := by rw [pow_add]
             _ = 13^i * (12^(K - (i + 1)) * 12) * y := by rw [pow_one 12]
             _ = 12 * (13^i * 12^(K - (i + 1)) * y) := by ring
      have h_step3 := step3_1 (a i) h12_dv (ha_card i)
      have h_next := ha_next_f i
      rw [← h_next] at h_step3
      have h_rhs : 13 * a i = 12 * (13^(i+1) * 12^(K - (i+1)) * y) := by
        calc 13 * a i = 13 * (13^i * 12^(K - i) * y) := by rw [h_ai_eq]
          _ = 13 * (13^i * 12^(K - (i + 1) + 1) * y) := by rw [hk_sub]
          _ = 13 * (13^i * (12^(K - (i + 1)) * 12^1) * y) := by rw [pow_add]
          _ = 13 * (13^i * (12^(K - (i + 1)) * 12) * y) := by rw [pow_one 12]
          _ = 12 * (13 * 13^i * 12^(K - (i + 1)) * y) := by ring
          _ = 12 * (13^1 * 13^i * 12^(K - (i + 1)) * y) := by rw [pow_one 13]
          _ = 12 * (13^(1 + i) * 12^(K - (i + 1)) * y) := by rw [← pow_add]
          _ = 12 * (13^(i + 1) * 12^(K - (i + 1)) * y) := by rw [add_comm 1 i]
      rw [h_rhs] at h_step3
      omega
  have h_aK : a K = 13^K * y := by
    have h_eq := h_ai K (le_refl K)
    rw [Nat.sub_self, pow_zero, mul_one] at h_eq
    exact h_eq
  have h2_aK : 2 ∣ a K := Nat.dvd_trans (show 2 ∣ 6 by decide) (h_div6 K)
  have h3_aK : 3 ∣ a K := Nat.dvd_trans (show 3 ∣ 6 by decide) (h_div6 K)
  rw [h_aK] at h2_aK h3_aK
  have h_not2_13pow : ∀ k, ¬ (2 ∣ 13^k) := by exact fun (k : ℕ) ↦ imo_2025_p4_8_0 k
  have h_not3_13pow : ∀ k, ¬ (3 ∣ 13^k) := by exact fun (k : ℕ) ↦ imo_2025_p4_8_1 k
  have h2_y : 2 ∣ y := by
    have hp : Nat.Prime 2 := Nat.prime_two
    rcases (Nat.Prime.dvd_mul hp).mp h2_aK with h2_13k | h2_y_dir
    .
      exact False.elim (h_not2_13pow K h2_13k)
    .
      exact h2_y_dir
  have h3_y : 3 ∣ y := by
    have hp : Nat.Prime 3 := by decide
    rcases (Nat.Prime.dvd_mul hp).mp h3_aK with h3_13k | h3_y_dir
    .
      exact False.elim (h_not3_13pow K h3_13k)
    .
      exact h3_y_dir
  have h6_y : 6 ∣ y := by
    have hlcm : Nat.lcm 2 3 ∣ y := Nat.lcm_dvd h2_y h3_y
    have hlcm_eq : Nat.lcm 2 3 = 6 := by decide
    rw [hlcm_eq] at hlcm
    exact hlcm
  rcases h6_y with ⟨m, hm_eq⟩
  have h_not2_m : ¬ (2 ∣ m) := by
    intro h2
    rcases h2 with ⟨j, hj_eq⟩
    have h12_y : 12 ∣ y := by
      use j
      calc y = 6 * m := hm_eq
           _ = 6 * (2 * j) := by rw [hj_eq]
           _ = 12 * j := by ring
    exact hy_not12 h12_y
  have hm_odd : Odd m := (Nat.even_or_odd m).resolve_left (fun h => h_not2_m (even_iff_two_dvd.mp h))
  have h_aK_M : a K = 6 * (13^K * m) := by
    rw [h_aK, hm_eq]; ring
  let M := 13^K * m
  have hM_not2 : ¬ (2 ∣ M) := by
    intro h2
    have hp_2 : Nat.Prime 2 := Nat.prime_two
    rcases (Nat.Prime.dvd_mul hp_2).mp h2 with h_a | h_b
    .
      exact h_not2_13pow K h_a
    .
      exact h_not2_m h_b
  have hM_cop10 : Nat.Coprime M 10 := by
    have hc : M.gcd 10 = 1 := by
      by_contra hc_neq
      have h_neq1 : M.gcd 10 ≠ 1 := hc_neq
      have h_neq0 : M.gcd 10 ≠ 0 := by
        intro h0
        have h_dv : M.gcd 10 ∣ 10 := Nat.gcd_dvd_right M 10
        rw [h0] at h_dv
        rcases h_dv with ⟨c, hc_eq⟩
        omega
      have h_prime : Nat.Prime (Nat.minFac (M.gcd 10)) := Nat.minFac_prime h_neq1
      have h_div10 : Nat.minFac (M.gcd 10) ∣ 10 := Nat.dvd_trans (Nat.minFac_dvd (M.gcd 10)) (Nat.gcd_dvd_right M 10)
      have h_divM : Nat.minFac (M.gcd 10) ∣ M := Nat.dvd_trans (Nat.minFac_dvd (M.gcd 10)) (Nat.gcd_dvd_left M 10)
      have hop : Nat.minFac (M.gcd 10) = 2 ∨ Nat.minFac (M.gcd 10) = 5 := by
        have hp10 : 10 = 2 * 5 := rfl
        rw [hp10] at h_div10
        rcases (Nat.Prime.dvd_mul h_prime).mp h_div10 with h2 | h5
        .
          left
          have h_le : Nat.minFac (M.gcd 10) ≤ 2 := Nat.le_of_dvd (by decide) h2
          have h_ge : 2 ≤ Nat.minFac (M.gcd 10) := h_prime.two_le
          omega
        .
          right
          have h_le : Nat.minFac (M.gcd 10) ≤ 5 := Nat.le_of_dvd (by decide) h5
          have h_cases : Nat.minFac (M.gcd 10) = 2 ∨ Nat.minFac (M.gcd 10) = 3 ∨ Nat.minFac (M.gcd 10) = 4 ∨ Nat.minFac (M.gcd 10) = 5 := by
            exact imo_2025_p4_8_2 M hM_not2 hc_neq hc_neq h_neq0 h_prime h_div10 h_divM h5 h_le
          rcases h_cases with h2' | h_c
          .
            exfalso; revert h5; rw [h2']; intro contra; rcases contra with ⟨c, hc_eq⟩; omega
          .
            rcases h_c with h3' | h_c2
            .
              exfalso; revert h5; rw [h3']; intro contra; rcases contra with ⟨c, hc_eq⟩; omega
            .
              rcases h_c2 with h4' | h5'
              .
                exfalso; revert h5; rw [h4']; intro contra; rcases contra with ⟨c, hc_eq⟩; omega
              .
                exact h5'
      rcases hop with p2 | p5
      .
        rw [p2] at h_divM
        exact hM_not2 h_divM
      .
        rw [p5] at h_divM
        rcases h_divM with ⟨j, hjM⟩
        have aK_eq : a K = 30 * j := by
          calc a K = 6 * M := h_aK_M
               _ = 6 * (5 * j) := by rw [hjM]
               _ = 30 * j := by ring
        have hnot_even : ¬ Even j := by
          intro h_ej
          have ⟨c, hc_eq⟩ := even_iff_two_dvd.mp h_ej
          have hj_M : 2 ∣ M := by
            use 5 * c
            calc M = 5 * j := hjM
                 _ = 5 * (2 * c) := by rw [hc_eq]
                 _ = 2 * (5 * c) := by ring
          exact hM_not2 hj_M
        have hj_odd : Odd j := (Nat.even_or_odd j).resolve_left hnot_even
        have h_step3 := step3_2_2 (a K) j aK_eq hj_odd (ha_card K)
        rcases h_step3 with ⟨h_odd_f, _⟩
        have h_next := ha_next_f K
        have h_odd_next : Odd (a (K + 1)) := by
          rw [h_next]
          exact h_odd_f
        exact h_not_odd (K + 1) h_odd_next
    exact hc
  have hm_cop10 : Nat.Coprime m 10 := by
    have hc : m.gcd 10 = 1 := by
      by_contra hm10
      have h_neq1 : m.gcd 10 ≠ 1 := hm10
      have h_neq0 : m.gcd 10 ≠ 0 := by
        intro h0
        have h_dv : m.gcd 10 ∣ 10 := Nat.gcd_dvd_right m 10
        rw [h0] at h_dv
        rcases h_dv with ⟨c, hc_eq⟩
        omega
      have h_prime : Nat.Prime (Nat.minFac (m.gcd 10)) := Nat.minFac_prime h_neq1
      have h_div10 : Nat.minFac (m.gcd 10) ∣ 10 := Nat.dvd_trans (Nat.minFac_dvd (m.gcd 10)) (Nat.gcd_dvd_right m 10)
      have h_div_m : Nat.minFac (m.gcd 10) ∣ m := Nat.dvd_trans (Nat.minFac_dvd (m.gcd 10)) (Nat.gcd_dvd_left m 10)
      have h_divM : Nat.minFac (m.gcd 10) ∣ M := by
        rcases h_div_m with ⟨c, hc_m⟩
        use 13^K * c
        exact imo_2025_p4_8_3 K m M c rfl hc_m
      have hdvd_gcd_M : Nat.minFac (m.gcd 10) ∣ M.gcd 10 := Nat.dvd_gcd h_divM h_div10
      have h_eq1 : M.gcd 10 = 1 := hM_cop10
      rw [h_eq1] at hdvd_gcd_M
      have h_le1 : Nat.minFac (m.gcd 10) ≤ 1 := Nat.le_of_dvd (by decide) hdvd_gcd_M
      have h_ge2 : 2 ≤ Nat.minFac (m.gcd 10) := h_prime.two_le
      omega
    exact hc
  have ha0_eq : a 0 = 6 * 12^K * m := by
    calc a 0 = 12^K * y := h_a0_eq
         _ = 12^K * (6 * m) := by rw [hm_eq]
         _ = 6 * 12^K * m := by ring
  have ha1_eq : a_1 = 6 * 12^K * m := by
    calc a_1 = a 0 := h_a_init
         _ = 6 * 12^K * m := ha0_eq
  exact ⟨K, m, hm_cop10, ha1_eq⟩

lemma imo_2025_p4_7_19 (A m : ℕ) (f : ℕ → ℕ) (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m) (k : ℕ) (L : List ℕ) (h_L : L = (f k).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  L.Nodup := by
  subst h_L
  simp

lemma imo_2025_p4_7_12 (A m : ℕ)
  (h_prop_mul : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors)
  (f : ℕ → ℕ)
  (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (k : ℕ)
  (hkA : k < A)
  (hmin : min k A = k)
  (N : ℕ)
  (h_N : N = (6 : ℕ) * (12 : ℕ) ^ (A - k - (1 : ℕ)) * (13 : ℕ) ^ k * m)
  (h_fk : f k = (12 : ℕ) * N)
  (h_N_pos : (0 : ℕ) < N) :
  (3 : ℕ) * N ∈ (f k).properDivisors := by
  have h1 : (12 : ℕ) = (4 : ℕ) * (3 : ℕ) := rfl
  have h2 : (12 : ℕ) * N = ((4 : ℕ) * (3 : ℕ)) * N := congrArg (fun x => x * N) h1
  have h3 : ((4 : ℕ) * (3 : ℕ)) * N = (4 : ℕ) * ((3 : ℕ) * N) := mul_assoc (4 : ℕ) (3 : ℕ) N
  have h4 : (12 : ℕ) * N = (4 : ℕ) * ((3 : ℕ) * N) := Eq.trans h2 h3
  have h5 : f k = (4 : ℕ) * ((3 : ℕ) * N) := Eq.trans h_fk h4
  have h6 : (1 : ℕ) < (4 : ℕ) := by decide
  have h7 : (0 : ℕ) < (3 : ℕ) := by decide
  have h8 : (0 : ℕ) < (3 : ℕ) * N := mul_pos h7 h_N_pos
  have h9 : f k = (4 : ℕ) * ((3 : ℕ) * N) → (1 : ℕ) < (4 : ℕ) → (0 : ℕ) < (3 : ℕ) * N → ((3 : ℕ) * N) ∈ (f k).properDivisors :=
    h_prop_mul (f k) ((3 : ℕ) * N) (4 : ℕ)
  have h10 : (1 : ℕ) < (4 : ℕ) → (0 : ℕ) < (3 : ℕ) * N → ((3 : ℕ) * N) ∈ (f k).properDivisors :=
    h9 h5
  have h11 : (0 : ℕ) < (3 : ℕ) * N → ((3 : ℕ) * N) ∈ (f k).properDivisors :=
    h10 h6
  have h12 : ((3 : ℕ) * N) ∈ (f k).properDivisors :=
    h11 h8
  exact h12

lemma imo_2025_p4_7_6 (A k : ℕ) :
  (0 : ℕ) < (12 : ℕ) ^ (A - min k A) := by
  positivity

lemma imo_2025_p4_7_7 (A k : ℕ) :
  (0 : ℕ) < (13 : ℕ) ^ min k A := by
  let m : ℕ := min k A
  have step3 : (13 : ℕ) > 0 := by decide
  have step4 : ∀ (b e : ℕ), b > 0 → b ^ e > 0 := by
    intro b e hb
    positivity
  have step5 : (13 : ℕ) > 0 → (13 : ℕ) ^ m > 0 := step4 13 m
  have step6 : (13 : ℕ) ^ m > 0 := step5 step3
  have step7 : (13 : ℕ) ^ min k A > 0 := step6
  have step8 : (0 : ℕ) < (13 : ℕ) ^ min k A := step7
  exact step8

lemma imo_2025_p4_7_5 (A m : ℕ) (f : ℕ → ℕ)
  (hf : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m) :
  (6 : ℕ) * (12 : ℕ) ^ A * m = f (0 : ℕ) := by
  have h1 : f (0 : ℕ) = (6 : ℕ) * (12 : ℕ) ^ (A - min (0 : ℕ) A) * (13 : ℕ) ^ min (0 : ℕ) A * m := by
    exact congrFun hf (0 : ℕ)
  have h2 : min (0 : ℕ) A = (0 : ℕ) := by
    simp
  have h3 : f (0 : ℕ) = (6 : ℕ) * (12 : ℕ) ^ (A - (0 : ℕ)) * (13 : ℕ) ^ (0 : ℕ) * m := by
    rw [h2] at h1
    exact h1
  have h4 : (13 : ℕ) ^ (0 : ℕ) = (1 : ℕ) := by
    rfl
  have h5 : A - (0 : ℕ) = A := by
    simp
  have h6 : f (0 : ℕ) = ((6 : ℕ) * (12 : ℕ) ^ A) * (1 : ℕ) * m := by
    rw [h4, h5] at h3
    exact h3
  have h7 : f (0 : ℕ) = (6 : ℕ) * (12 : ℕ) ^ A * m := by
    have h_mul_one : ((6 : ℕ) * (12 : ℕ) ^ A) * (1 : ℕ) = (6 : ℕ) * (12 : ℕ) ^ A := by
      exact mul_one ((6 : ℕ) * (12 : ℕ) ^ A)
    rw [h_mul_one] at h6
    exact h6
  symm
  exact h7

lemma imo_2025_p4_7_2 :
  ∀ (x y : ℕ), y ∈ x.properDivisors → ∃ (d : ℕ), (2 : ℕ) ≤ d ∧ x = y * d := by
  intro x y hy
  have h1 : y ∣ x ∧ y < x := Nat.mem_properDivisors.mp hy
  have h_div : y ∣ x := h1.1
  have h_lt : y < x := h1.2
  rcases h_div with ⟨d, hd⟩
  have h_subst : y < y * d := by
    have h_lt_copy := h_lt
    rw [hd] at h_lt_copy
    exact h_lt_copy
  have hd_not_0 : d ≠ 0 := by
    intro h_eq
    have h_subst_copy := h_subst
    rw [h_eq] at h_subst_copy
    rw [mul_zero] at h_subst_copy
    omega
  have hd_not_1 : d ≠ 1 := by
    intro h_eq
    have h_subst_copy := h_subst
    rw [h_eq] at h_subst_copy
    rw [mul_one] at h_subst_copy
    omega
  have h2 : 2 ≤ d := by
    omega
  exact ⟨d, h2, hd⟩

lemma imo_2025_p4_7_1 :
  ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors :=
by
  intro x y c H1 H2 H3
  have h2 : y ∈ x.properDivisors ↔ y ∣ x ∧ y < x := mem_properDivisors
  have h3 : x = y * c := by
    calc x = c * y := H1
         _ = y * c := mul_comm c y
  have h4 : y ∣ x := ⟨c, h3⟩
  have h5 : 1 * y < c * y := mul_lt_mul_of_pos_right H2 H3
  have h6_id : 1 * y = y := one_mul y
  have h6 : y < c * y := by
    rw [h6_id] at h5
    exact h5
  have h7 : y < x := by
    rw [← H1] at h6
    exact h6
  have h8 : y ∣ x ∧ y < x := And.intro h4 h7
  exact h2.mpr h8

lemma imo_2025_p4_7_13 (A m : ℕ) (f : ℕ → ℕ)
    (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
    (k : ℕ) (L : List ℕ)
    (h_L : L = (f k).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  List.Pairwise (fun (a b : ℕ) => a ≥ b) L := by
  subst h_L
  exact Finset.pairwise_sort (r := (· ≥ ·)) _

lemma imo_2025_p4_7_11 (A m : ℕ)
  (h_prop_mul : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors)
  (f : ℕ → ℕ)
  (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (k : ℕ)
  (N : ℕ)
  (h_N : N = (6 : ℕ) * (12 : ℕ) ^ (A - k - (1 : ℕ)) * (13 : ℕ) ^ k * m)
  (h_fk : f k = (12 : ℕ) * N)
  (h_N_pos : (0 : ℕ) < N) :
  (4 : ℕ) * N ∈ (f k).properDivisors := by
  have h2 : f k = (12 : ℕ) * N := h_fk
  have h3 : (12 : ℕ) = (3 : ℕ) * (4 : ℕ) := by norm_num
  have h4 : f k = ((3 : ℕ) * (4 : ℕ)) * N := by
    have h2_copy := h2
    rw [h3] at h2_copy
    exact h2_copy
  have h5 : ∀ a b c : ℕ, (a * b) * c = a * (b * c) := by
    intro a b c
    exact Nat.mul_assoc a b c
  have h6 : ((3 : ℕ) * (4 : ℕ)) * N = (3 : ℕ) * ((4 : ℕ) * N) := h5 3 4 N
  have h7 : f k = (3 : ℕ) * ((4 : ℕ) * N) := Eq.trans h4 h6
  have h8 : (1 : ℕ) < (3 : ℕ) := by norm_num
  have h9 : (0 : ℕ) < (4 : ℕ) := by norm_num
  have h10 : (0 : ℕ) < N := h_N_pos
  have h11 : ∀ u v : ℕ, (0 : ℕ) < u → (0 : ℕ) < v → (0 : ℕ) < u * v := by
    intro u v hu hv
    exact Nat.mul_pos hu hv
  have h12 : (0 : ℕ) < (4 : ℕ) * N := h11 4 N h9 h10
  have h13 : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors := h_prop_mul
  have h14 : f k = (3 : ℕ) * ((4 : ℕ) * N) → (1 : ℕ) < (3 : ℕ) → (0 : ℕ) < (4 : ℕ) * N → (4 : ℕ) * N ∈ (f k).properDivisors :=
    h13 (f k) ((4 : ℕ) * N) (3 : ℕ)
  have h15 : (1 : ℕ) < (3 : ℕ) → (0 : ℕ) < (4 : ℕ) * N → (4 : ℕ) * N ∈ (f k).properDivisors := h14 h7
  have h16 : (0 : ℕ) < (4 : ℕ) * N → (4 : ℕ) * N ∈ (f k).properDivisors := h15 h8
  have h17 : (4 : ℕ) * N ∈ (f k).properDivisors := h16 h12
  exact h17

lemma imo_2025_p4_7_10
  (A m : ℕ)
  (h_prop_mul : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors)
  (h_prop2 : ∀ (x y : ℕ), y ∈ x.properDivisors → ∃ (d : ℕ), (2 : ℕ) ≤ d ∧ x = y * d)
  (hmpos : (0 : ℕ) < m)
  (f : ℕ → ℕ)
  (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (h_f_pos : ∀ (k : ℕ), (0 : ℕ) < f k)
  (k : ℕ)
  (hkA : k < A)
  (hmin : min k A = k)
  (N : ℕ)
  (h_N : N = (6 : ℕ) * (12 : ℕ) ^ (A - k - (1 : ℕ)) * (13 : ℕ) ^ k * m)
  (h_fk : f k = (12 : ℕ) * N)
  (h_N_pos : (0 : ℕ) < N) :
  (6 : ℕ) * N ∈ (f k).properDivisors := by
  have step2 : (12 : ℕ) = (2 : ℕ) * (6 : ℕ) := rfl
  have step3 : f k = ((2 : ℕ) * (6 : ℕ)) * N := Eq.trans h_fk (congrArg (fun (x : ℕ) => x * N) step2)
  have step4 : ((2 : ℕ) * (6 : ℕ)) * N = (2 : ℕ) * ((6 : ℕ) * N) := mul_assoc (2 : ℕ) (6 : ℕ) N
  have step5 : f k = (2 : ℕ) * ((6 : ℕ) * N) := Eq.trans step3 step4
  have step6 : (1 : ℕ) < (2 : ℕ) := by norm_num
  have step7 : (0 : ℕ) < (6 : ℕ) := by norm_num
  have step8 : (0 : ℕ) < (6 : ℕ) * N := mul_pos step7 h_N_pos
  have step9 : f k = (2 : ℕ) * ((6 : ℕ) * N) → (1 : ℕ) < (2 : ℕ) → (0 : ℕ) < (6 : ℕ) * N → ((6 : ℕ) * N) ∈ (f k).properDivisors :=
    h_prop_mul (f k) ((6 : ℕ) * N) (2 : ℕ)
  exact step9 step5 step6 step8

lemma imo_2025_p4_7_8 (A k : ℕ) (hkA : k < A) :
  (0 : ℕ) < (12 : ℕ) ^ (A - k - (1 : ℕ)) :=
by
  let x : ℕ := A - k - (1 : ℕ)
  have _hx_nat : x = A - k - (1 : ℕ) := rfl
  have h_thm : ∀ (b y : ℕ), 0 < b → 0 < b ^ y := by
    intro b y hb
    induction y with
    | zero =>
      exact Nat.zero_lt_one
    | succ d hd =>
      exact Nat.mul_pos hd hb
  have h_subst : 0 < (12 : ℕ) → 0 < (12 : ℕ) ^ x := h_thm (12 : ℕ) x
  have h_12_pos : 0 < (12 : ℕ) := Nat.zero_lt_succ 11
  have h_12_pow_pos : 0 < (12 : ℕ) ^ x := h_subst h_12_pos
  have h_res : 0 < (12 : ℕ) ^ (A - k - (1 : ℕ)) := h_12_pow_pos
  exact h_res

lemma imo_2025_p4_7_18 (A m : ℕ) (hmpos : (0 : ℕ) < m)
  (f : ℕ → ℕ) (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (k : ℕ) (hkA : A ≤ k) (hmin : min k A = A)
  (M : ℕ) (h_M : M = (13 : ℕ) ^ A * m)
  (h_fk : f k = (6 : ℕ) * M) (h_M_pos : (0 : ℕ) < M)
  (L : List ℕ) (h_L : L = (f k).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  List.Pairwise (fun (a b : ℕ) => a ≥ b) L := by
  let R : ℕ → ℕ → Prop := fun (a b : ℕ) => a ≥ b
  have step5 : List.Sorted (fun (a b : ℕ) => a ≥ b) ((f k).properDivisors.sort (fun (a b : ℕ) => a ≥ b)) := by
    apply Finset.sort_sorted
  have step6 : List.Sorted (fun (a b : ℕ) => a ≥ b) ((f k).properDivisors.sort (fun (a b : ℕ) => a ≥ b)) ↔
               List.Pairwise (fun (a b : ℕ) => a ≥ b) ((f k).properDivisors.sort (fun (a b : ℕ) => a ≥ b)) :=
    Iff.rfl
  have step7 : List.Pairwise (fun (a b : ℕ) => a ≥ b) ((f k).properDivisors.sort (fun (a b : ℕ) => a ≥ b)) :=
    step6.mp step5
  have step8 : List.Pairwise (fun (a b : ℕ) => a ≥ b) L := by
    have h_tmp := step7
    change List.Pairwise (fun (a b : ℕ) => a ≥ b) ((f k).properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)) at h_tmp
    rw [← h_L] at h_tmp
    exact h_tmp
  exact step8

lemma imo_2025_p4_7_16 (A m : ℕ)
  (h_prop_mul : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors)
  (hmpos : (0 : ℕ) < m)
  (f : ℕ → ℕ)
  (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (h_f_pos : ∀ (k : ℕ), (0 : ℕ) < f k)
  (k : ℕ)
  (hkA : A ≤ k)
  (hmin : min k A = A)
  (M : ℕ)
  (h_M : M = (13 : ℕ) ^ A * m)
  (h_fk : f k = (6 : ℕ) * M)
  (h_M_pos : (0 : ℕ) < M) :
  (3 : ℕ) * M ∈ (f k).properDivisors := by
  have step2 : (0 : ℕ) < M := h_M_pos
  have step3 : (0 : ℕ) < (3 : ℕ) := by norm_num
  have step4 : (0 : ℕ) < (3 : ℕ) * M := mul_pos step3 step2
  have step5 : (6 : ℕ) = (2 : ℕ) * (3 : ℕ) := rfl
  have step6 : f k = (6 : ℕ) * M := h_fk
  have step7 : f k = ((2 : ℕ) * (3 : ℕ)) * M := by
    rw [step5] at step6
    exact step6
  have step8 : ((2 : ℕ) * (3 : ℕ)) * M = (2 : ℕ) * ((3 : ℕ) * M) := by rw [mul_assoc]
  have step9 : f k = (2 : ℕ) * ((3 : ℕ) * M) := Eq.trans step7 step8
  have step10 : (1 : ℕ) < (2 : ℕ) := by norm_num
  have step11 : f k = (2 : ℕ) * ((3 : ℕ) * M) → (1 : ℕ) < (2 : ℕ) → (0 : ℕ) < (3 : ℕ) * M → (3 : ℕ) * M ∈ (f k).properDivisors :=
    h_prop_mul (f k) ((3 : ℕ) * M) (2 : ℕ)
  have step12 : (1 : ℕ) < (2 : ℕ) → (0 : ℕ) < (3 : ℕ) * M → (3 : ℕ) * M ∈ (f k).properDivisors :=
    step11 step9
  have step13 : (0 : ℕ) < (3 : ℕ) * M → (3 : ℕ) * M ∈ (f k).properDivisors :=
    step12 step10
  have step14 : (3 : ℕ) * M ∈ (f k).properDivisors :=
    step13 step4
  exact step14

lemma imo_2025_p4_7_9 (k : ℕ) :
  (0 : ℕ) < (13 : ℕ) ^ k := by
  have step2_pos : (0 : ℕ) < 13 := by decide
  induction k with
  | zero =>
    have step3_eval : (13 : ℕ) ^ 0 = (1 : ℕ) := by rfl
    rw [step3_eval]
    exact zero_lt_one
  | succ n ih =>
    have step5_ineq : (0 : ℕ) * 13 < (13 : ℕ) ^ n * 13 := Nat.mul_lt_mul_of_pos_right ih step2_pos
    have zero_prop : (0 : ℕ) * 13 = 0 := by rfl
    rw [zero_prop] at step5_ineq
    have pow_rule : (13 : ℕ) ^ n * 13 = (13 : ℕ) ^ (Nat.succ n) := by rfl
    rw [pow_rule] at step5_ineq
    exact step5_ineq

lemma imo_2025_p4_7_3 (m : ℕ) (hm : m.Coprime (10 : ℕ)) (hmpos : (0 : ℕ) < m)
  (h_coprime : ∀ (k : ℕ), ((13 : ℕ) ^ k * m).Coprime (10 : ℕ)) (k y : ℕ)
  (hc : (13 : ℕ) ^ k * m = (2 : ℕ) * y) :
  (2 : ℕ) ∣ (13 : ℕ) ^ k * m := by
  have step_4 : (13 : ℕ) ^ k * m = (2 : ℕ) * y :=
    hc
  have step_5 : ((2 : ℕ) ∣ (13 : ℕ) ^ k * m) ↔ ∃ (c : ℕ), (13 : ℕ) ^ k * m = (2 : ℕ) * c :=
    Iff.intro (fun h => h) (fun h => h)
  have step_6 : ∃ (c : ℕ), (13 : ℕ) ^ k * m = (2 : ℕ) * c :=
    Exists.intro y step_4
  have step_7 : (2 : ℕ) ∣ (13 : ℕ) ^ k * m :=
    step_5.mpr step_6
  exact step_7

lemma imo_2025_p4_7_15 (A : ℕ) :
  (0 : ℕ) < (13 : ℕ) ^ A := by
  positivity

lemma imo_2025_p4_7_14 (f : ℕ → ℕ) (k : ℕ) (L : List ℕ)
  (h_L : L = (f k).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)
  (hs : List.Pairwise (fun (a b : ℕ) => a ≥ b) L) :
  L.Nodup := by
  subst h_L
  simp

lemma imo_2025_p4_7_0 :
  ∀ (L : List ℕ) (d1 d2 d3 : ℕ),
    List.Pairwise (fun (a b : ℕ) => a ≥ b) L →
      L.Nodup →
        d1 > d2 →
          d2 > d3 →
            d1 ∈ L →
              d2 ∈ L →
                d3 ∈ L →
                  (∀ y ∈ L, y = d1 ∨ y = d2 ∨ y ≤ d3) →
                    (3 : ℕ) ≤ L.length ∧ L[(0 : ℕ)]! = d1 ∧ L[(1 : ℕ)]! = d2 ∧ L[(2 : ℕ)]! = d3 := by
  intro L d1 d2 d3 h_pw h_nodup h_d1_gt_d2 h_d2_gt_d3 h_d1_in h_d2_in h_d3_in h_cond
  have h_d1_gt_d3 : d1 > d3 := by omega
  obtain ⟨x0, L0, rfl⟩ : ∃ x0 L0, L = x0 :: L0 := by
    cases L with
    | nil => cases h_d1_in
    | cons head tail => exact ⟨head, tail, rfl⟩
  obtain ⟨x1, L1, rfl⟩ : ∃ x1 L1, L0 = x1 :: L1 := by
    cases L0 with
    | nil =>
      have eq1 : d1 = x0 := by
        rcases List.mem_cons.mp h_d1_in with rfl | hc
        .
          rfl
        .
          cases hc
      have eq2 : d2 = x0 := by
        rcases List.mem_cons.mp h_d2_in with rfl | hc
        .
          rfl
        .
          cases hc
      exfalso; omega
    | cons head tail => exact ⟨head, tail, rfl⟩
  obtain ⟨x2, L2, rfl⟩ : ∃ x2 L2, L1 = x2 :: L2 := by
    cases L1 with
    | nil =>
      have h1 : d1 = x0 ∨ d1 = x1 := by
        rcases List.mem_cons.mp h_d1_in with rfl | h_tail
        .
          exact Or.inl rfl
        .
          rcases List.mem_cons.mp h_tail with rfl | hc
          .
            exact Or.inr rfl
          .
            cases hc
      have h2 : d2 = x0 ∨ d2 = x1 := by
        rcases List.mem_cons.mp h_d2_in with rfl | h_tail
        .
          exact Or.inl rfl
        .
          rcases List.mem_cons.mp h_tail with rfl | hc
          .
            exact Or.inr rfl
          .
            cases hc
      have h3 : d3 = x0 ∨ d3 = x1 := by
        rcases List.mem_cons.mp h_d3_in with rfl | h_tail
        .
          exact Or.inl rfl
        .
          rcases List.mem_cons.mp h_tail with rfl | hc
          .
            exact Or.inr rfl
          .
            cases hc
      exfalso
      rcases h1 with rfl | rfl
      .
        rcases h2 with rfl | rfl
        .
          omega
        .
          rcases h3 with rfl | rfl
          .
            omega
          .
            omega
      .
        rcases h2 with rfl | rfl
        .
          rcases h3 with rfl | rfl
          .
            omega
          .
            omega
        .
          omega
    | cons head tail => exact ⟨head, tail, rfl⟩
  have ⟨hpw_x0, hpw_rest1⟩ := List.pairwise_cons.mp h_pw
  have ⟨hnodup_x0, hnodup_rest1⟩ := List.nodup_cons.mp h_nodup
  have ⟨hpw_x1, hpw_rest2⟩ := List.pairwise_cons.mp hpw_rest1
  have ⟨hnodup_x1, hnodup_rest2⟩ := List.nodup_cons.mp hnodup_rest1
  have ⟨hpw_x2, hpw_rest3⟩ := List.pairwise_cons.mp hpw_rest2
  have h_x0_ge_x1 : x0 ≥ x1 := hpw_x0 x1 (List.mem_cons.mpr (Or.inl rfl))
  have h_x0_ne_x1 : x0 ≠ x1 := by
    intro hc
    apply hnodup_x0
    rw [hc]
    exact List.mem_cons.mpr (Or.inl rfl)
  have h_x0_gt_x1 : x0 > x1 := lt_of_le_of_ne h_x0_ge_x1 h_x0_ne_x1.symm
  have h_x1_ge_x2 : x1 ≥ x2 := hpw_x1 x2 (List.mem_cons.mpr (Or.inl rfl))
  have h_x1_ne_x2 : x1 ≠ x2 := by
    intro hc
    apply hnodup_x1
    rw [hc]
    exact List.mem_cons.mpr (Or.inl rfl)
  have h_x1_gt_x2 : x1 > x2 := lt_of_le_of_ne h_x1_ge_x2 h_x1_ne_x2.symm
  have h_x0_mem : x0 ∈ x0 :: x1 :: x2 :: L2 :=
    List.mem_cons.mpr (Or.inl rfl)
  have h_cond_x0 := h_cond x0 h_x0_mem
  have h_d1_le_x0 : d1 ≤ x0 := by
    rcases List.mem_cons.mp h_d1_in with rfl | h_in
    .
      exact le_rfl
    .
      exact hpw_x0 d1 h_in
  have h_x0_eq_d1 : x0 = d1 := by
    rcases h_cond_x0 with eq1 | eq2 | le3
    .
      exact eq1
    .
      exfalso; omega
    .
      exfalso; omega
  have h_x1_mem_full : x1 ∈ x0 :: x1 :: x2 :: L2 :=
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have h_cond_x1 := h_cond x1 h_x1_mem_full
  have h_d2_in_tail : d2 ∈ x1 :: x2 :: L2 := by
    rcases List.mem_cons.mp h_d2_in with rfl | h_t
    .
      exfalso; omega
    .
      exact h_t
  have h_d2_le_x1 : d2 ≤ x1 := by
    rcases List.mem_cons.mp h_d2_in_tail with rfl | h_in
    .
      exact le_rfl
    .
      exact hpw_x1 d2 h_in
  have h_x1_eq_d2 : x1 = d2 := by
    rcases h_cond_x1 with eq1 | eq2 | le3
    .
      exfalso; omega
    .
      exact eq2
    .
      exfalso; omega
  have h_x2_mem_full : x2 ∈ x0 :: x1 :: x2 :: L2 :=
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  have h_cond_x2 := h_cond x2 h_x2_mem_full
  have h_d3_in_tail : d3 ∈ x2 :: L2 := by
    rcases List.mem_cons.mp h_d3_in with rfl | h_t1
    .
      exfalso; omega
    .
      rcases List.mem_cons.mp h_t1 with rfl | h_t2
      .
        exfalso; omega
      .
        exact h_t2
  have h_d3_le_x2 : d3 ≤ x2 := by
    rcases List.mem_cons.mp h_d3_in_tail with rfl | h_in
    .
      exact le_rfl
    .
      exact hpw_x2 d3 h_in
  have h_x2_eq_d3 : x2 = d3 := by
    rcases h_cond_x2 with eq1 | eq2 | le3
    .
      exfalso; omega
    .
      exfalso; omega
    .
      omega
  have h_len : 3 ≤ (x0 :: x1 :: x2 :: L2).length := by
    simp only [List.length]
    omega
  exact ⟨h_len, h_x0_eq_d1, h_x1_eq_d2, h_x2_eq_d3⟩

lemma imo_2025_p4_7_17
  (A m : ℕ)
  (hm : m.Coprime (10 : ℕ))
  (h_prop_mul : ∀ (x y c : ℕ), x = c * y → (1 : ℕ) < c → (0 : ℕ) < y → y ∈ x.properDivisors)
  (h_prop2 : ∀ (x y : ℕ), y ∈ x.properDivisors → ∃ (d : ℕ), (2 : ℕ) ≤ d ∧ x = y * d)
  (hmpos : (0 : ℕ) < m)
  (h_coprime : ∀ (k : ℕ), ((13 : ℕ) ^ k * m).Coprime (10 : ℕ))
  (hM_no2 : ∀ (k y : ℕ), (13 : ℕ) ^ k * m ≠ (2 : ℕ) * y)
  (hM_no5 : ∀ (k y : ℕ), (13 : ℕ) ^ k * m ≠ (5 : ℕ) * y)
  (f : ℕ → ℕ)
  (h_f : f = fun (k : ℕ) => (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m)
  (h_f0 : (6 : ℕ) * (12 : ℕ) ^ A * m = f (0 : ℕ))
  (h_f_pos : ∀ (k : ℕ), (0 : ℕ) < f k)
  (k : ℕ)
  (hkA : A ≤ k)
  (hmin : min k A = A)
  (hmin1 : min (k + (1 : ℕ)) A = A)
  (M : ℕ)
  (h_M : M = (13 : ℕ) ^ A * m)
  (h_fk : f k = (6 : ℕ) * M)
  (h_fk1 : f (k + (1 : ℕ)) = (6 : ℕ) * M)
  (h_M_pos : (0 : ℕ) < M)
  (hA_div : (3 : ℕ) * M ∈ (f k).properDivisors) :
  (2 : ℕ) * M ∈ (f k).properDivisors := by
  have step2 : f k = (6 : ℕ) * M := h_fk
  have step3 : (6 : ℕ) = (3 : ℕ) * (2 : ℕ) := rfl
  have step4 : f k = ((3 : ℕ) * (2 : ℕ)) * M := by
    rw [step3] at step2
    exact step2
  have step5 : ((3 : ℕ) * (2 : ℕ)) * M = (3 : ℕ) * ((2 : ℕ) * M) := mul_assoc (3 : ℕ) (2 : ℕ) M
  have step6 : f k = (3 : ℕ) * ((2 : ℕ) * M) := Eq.trans step4 step5
  have step7 : (1 : ℕ) < (3 : ℕ) := by decide
  have step8 : (0 : ℕ) < M := h_M_pos
  have step9 : (0 : ℕ) < (2 : ℕ) := by decide
  have step10 : (0 : ℕ) < (2 : ℕ) * M := Nat.mul_pos step9 step8
  have step11 : f k = (3 : ℕ) * ((2 : ℕ) * M) → (1 : ℕ) < (3 : ℕ) → (0 : ℕ) < (2 : ℕ) * M → ((2 : ℕ) * M) ∈ (f k).properDivisors :=
    h_prop_mul (f k) ((2 : ℕ) * M) (3 : ℕ)
  exact step11 step6 step7 step10

lemma imo_2025_p4_7_4 (m : ℕ) (hm : m.Coprime (10 : ℕ)) (hmpos : (0 : ℕ) < m)
    (h_coprime : ∀ (k : ℕ), ((13 : ℕ) ^ k * m).Coprime (10 : ℕ))
    (hM_no2 : ∀ (k y : ℕ), (13 : ℕ) ^ k * m ≠ (2 : ℕ) * y)
    (k y : ℕ) (hc : (13 : ℕ) ^ k * m = (5 : ℕ) * y) :
  (5 : ℕ) ∣ (13 : ℕ) ^ k * m := by
  have h_exists : ∃ (c : ℕ), (13 : ℕ) ^ k * m = (5 : ℕ) * c := by
    exact ⟨y, hc⟩
  exact h_exists

lemma imo_2025_p4_7 :
  {n : ℕ | ∃ (a : ℕ) (m : ℕ), m.Coprime (10 : ℕ) ∧ n = (6 : ℕ) * (12 : ℕ) ^ a * m} ⊆
    {a₁ : ℕ |
      ∃ (a : ℕ → ℕ),
        (∀ (n : ℕ), (0 : ℕ) < a n) ∧
          (∀ (n : ℕ), (3 : ℕ) ≤ (a n).properDivisors.card) ∧
            (∀ (n : ℕ),
                a (n + (1 : ℕ)) =
                  ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
                      ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
                    ((a n).properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!) ∧
              a₁ = a (0 : ℕ)} := by
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  rcases hn with ⟨A, m, hm, rfl⟩
  have h_list_prop : ∀ (L : List ℕ) (d1 d2 d3 : ℕ),
    L.Pairwise (fun a b => a ≥ b) → L.Nodup →
    d1 > d2 → d2 > d3 →
    d1 ∈ L → d2 ∈ L → d3 ∈ L →
    (∀ y ∈ L, y = d1 ∨ y = d2 ∨ y ≤ d3) →
    3 ≤ L.length ∧ L[0]! = d1 ∧ L[1]! = d2 ∧ L[2]! = d3 := by
      exact
        fun (L : List ℕ) (d1 d2 d3 : ℕ) (a : List.Pairwise (fun (a b : ℕ) ↦ a ≥ b) L)
          (a_1 : L.Nodup) (a_2 : d1 > d2) (a_3 : d2 > d3) (a_4 : d1 ∈ L) (a_5 : d2 ∈ L)
          (a_6 : d3 ∈ L) (a_7 : ∀ y ∈ L, y = d1 ∨ y = d2 ∨ y ≤ d3) ↦
        imo_2025_p4_7_0 L d1 d2 d3 a a_1 a_2 a_3 a_4 a_5 a_6 a_7
  have h_prop_mul : ∀ x y c, x = c * y → 1 < c → 0 < y → y ∈ x.properDivisors := by
    exact fun (x y c : ℕ) (a : x = c * y) (a_1 : (1 : ℕ) < c) (a_2 : (0 : ℕ) < y) ↦
      imo_2025_p4_7_1 x y c a a_1 a_2
  have h_prop2 : ∀ x y, y ∈ x.properDivisors → ∃ d, 2 ≤ d ∧ x = y * d := by
    exact fun (x y : ℕ) (a : y ∈ x.properDivisors) ↦ imo_2025_p4_7_2 x y a
  have hmpos : 0 < m := by
    by_contra h
    have e : m = 0 := by omega
    subst e
    have h_gcd_1 : Nat.gcd 0 10 = 10 := rfl
    have h_gcd_2 : Nat.gcd 0 10 = 1 := hm
    rw [h_gcd_1] at h_gcd_2
    revert h_gcd_2
    decide
  have h_coprime : ∀ k, Nat.Coprime (13 ^ k * m) 10 := by
    intro k
    have h13 : Nat.Coprime 13 10 := by decide
    have hk : Nat.Coprime (13 ^ k) 10 := Nat.Coprime.pow_left k h13
    exact Nat.Coprime.mul hk hm
  have hM_no2 : ∀ k y, 13 ^ k * m ≠ 2 * y := by
    intro k y hc
    have h2 : 2 ∣ 13 ^ k * m := by exact imo_2025_p4_7_3 m hm hmpos h_coprime k y hc
    have abs := Nat.dvd_gcd h2 (by decide : 2 ∣ 10)
    have h_gcd : Nat.gcd (13 ^ k * m) 10 = 1 := h_coprime k
    rw [h_gcd] at abs
    omega
  have hM_no5 : ∀ k y, 13 ^ k * m ≠ 5 * y := by
    intro k y hc
    have h5 : 5 ∣ 13 ^ k * m := by exact imo_2025_p4_7_4 m hm hmpos h_coprime hM_no2 k y hc
    have abs := Nat.dvd_gcd h5 (by decide : 5 ∣ 10)
    have h_gcd : Nat.gcd (13 ^ k * m) 10 = 1 := h_coprime k
    rw [h_gcd] at abs
    omega
  let f : ℕ → ℕ := fun k => 6 * 12 ^ (A - min k A) * 13 ^ min k A * m
  have h_f0 : 6 * 12 ^ A * m = f 0 := by exact imo_2025_p4_7_5 A m f rfl
  have h_f_pos : ∀ k, 0 < f k := by
    intro k
    dsimp [f]
    have p1 : 0 < (6 : ℕ) := by decide
    have p2 : 0 < (12 : ℕ) ^ (A - min k A) := by exact imo_2025_p4_7_6 A k
    have p3 : 0 < (13 : ℕ) ^ min k A := by exact imo_2025_p4_7_7 A k
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3) hmpos
  have h_main : ∀ k, 3 ≤ ((f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2)).length ∧
    f (k + 1) = ((f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2))[0]! + ((f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2))[1]! + ((f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2))[2]! := by
    intro k
    rcases lt_or_ge k A with hkA | hkA
    ·
      have hmin : min k A = k := Nat.min_eq_left (le_of_lt hkA)
      have hmin1 : min (k + 1) A = k + 1 := Nat.min_eq_left (by omega)
      let N := 6 * 12 ^ (A - k - 1) * 13 ^ k * m
      have h_fk : f k = 12 * N := by
        dsimp [f]; rw [hmin]
        have h1 : A - k = A - k - 1 + 1 := by omega
        rw [h1, Nat.pow_add, Nat.pow_one]
        change 6 * (12 ^ (A - k - 1) * 12) * 13 ^ k * m = 12 * (6 * 12 ^ (A - k - 1) * 13 ^ k * m)
        ring
      have h_fk1 : f (k + 1) = 13 * N := by
        dsimp [f]; rw [hmin1]
        have h1 : A - (k + 1) = A - k - 1 := by omega
        rw [h1, Nat.pow_add, Nat.pow_one]
        change 6 * 12 ^ (A - k - 1) * (13 ^ k * 13) * m = 13 * (6 * 12 ^ (A - k - 1) * 13 ^ k * m)
        ring
      have h_N_pos : 0 < N := by
        change 0 < 6 * 12 ^ (A - k - 1) * 13 ^ k * m
        have p1 : 0 < (6 : ℕ) := by decide
        have p2 : 0 < (12 : ℕ) ^ (A - k - 1) := by exact imo_2025_p4_7_8 A k hkA
        have p3 : 0 < (13 : ℕ) ^ k := by exact imo_2025_p4_7_9 k
        have p4 : 0 < m := hmpos
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3) p4
      have hA_div : 6 * N ∈ (f k).properDivisors := by
        exact
          imo_2025_p4_7_10 A m h_prop_mul h_prop2 hmpos f rfl h_f_pos k hkA hmin N rfl h_fk h_N_pos
      have hB_div : 4 * N ∈ (f k).properDivisors := by
        exact imo_2025_p4_7_11 A m h_prop_mul f rfl k N rfl h_fk h_N_pos
      have hC_div : 3 * N ∈ (f k).properDivisors := by
        exact imo_2025_p4_7_12 A m h_prop_mul f rfl k hkA hmin N rfl h_fk h_N_pos
      have hAll : ∀ y ∈ (f k).properDivisors, y = 6 * N ∨ y = 4 * N ∨ y ≤ 3 * N := by
        intro y hy
        rw [h_fk] at hy
        rcases h_prop2 (12 * N) y hy with ⟨d, hd1, hd2⟩
        have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d := by omega
        rcases hd_cases with rfl | rfl | rfl | hd
        .
          left; have : 12 * N = y * 2 := hd2; omega
        .
          right; left; have : 12 * N = y * 3 := hd2; omega
        .
          right; right; have : 12 * N = y * 4 := hd2; omega
        .
          right; right
          have h_le : y * 5 ≤ y * d := Nat.mul_le_mul_left y hd
          have hz : y * d = 12 * N := hd2.symm
          rw [hz] at h_le
          omega
      let L := (f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2)
      have hs : L.Pairwise (fun a b => a ≥ b) := by
        exact
          imo_2025_p4_7_13 A m
            (fun (k : ℕ) ↦ (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m) rfl k L rfl
      have hn : L.Nodup := by exact imo_2025_p4_7_14 f k L rfl hs
      have hAll_L : ∀ y ∈ L, y = 6 * N ∨ y = 4 * N ∨ y ≤ 3 * N := by
        intro y hy; rw [Finset.mem_sort] at hy; exact hAll y hy
      have hh_eval := h_list_prop L (6 * N) (4 * N) (3 * N) hs hn
        (by omega)
        (by omega)
        (by rw [Finset.mem_sort]; exact hA_div)
        (by rw [Finset.mem_sort]; exact hB_div)
        (by rw [Finset.mem_sort]; exact hC_div)
        hAll_L
      rcases hh_eval with ⟨h_len, h0, h1, h2⟩
      have h_sum : 6 * N + 4 * N + 3 * N = 13 * N := by omega
      have h_get : L[0]! + L[1]! + L[2]! = 13 * N := by rw [h0, h1, h2]; exact h_sum
      rw [← h_fk1] at h_get
      exact ⟨h_len, h_get.symm⟩
    ·
      have hmin : min k A = A := Nat.min_eq_right hkA
      have hmin1 : min (k + 1) A = A := Nat.min_eq_right (by omega)
      let M := 13 ^ A * m
      have h_fk : f k = 6 * M := by
        dsimp [f]; rw [hmin, Nat.sub_self, Nat.pow_zero]
        change 6 * 1 * 13 ^ A * m = 6 * (13 ^ A * m)
        ring
      have h_fk1 : f (k + 1) = 6 * M := by
        dsimp [f]; rw [hmin1, Nat.sub_self, Nat.pow_zero]
        change 6 * 1 * 13 ^ A * m = 6 * (13 ^ A * m)
        ring
      have h_M_pos : 0 < M := by
        change 0 < 13 ^ A * m
        have p1 : 0 < (13 : ℕ) ^ A := by exact imo_2025_p4_7_9 A
        exact Nat.mul_pos p1 hmpos
      have hA_div : 3 * M ∈ (f k).properDivisors := by
        exact imo_2025_p4_7_16 A m h_prop_mul hmpos f rfl h_f_pos k hkA hmin M rfl h_fk h_M_pos
      have hB_div : 2 * M ∈ (f k).properDivisors := by
        apply imo_2025_p4_7_17 A m hm h_prop_mul h_prop2 hmpos h_coprime hM_no2 hM_no5 f rfl h_f0
          h_f_pos k hkA hmin hmin1 M rfl h_fk h_fk1 h_M_pos hA_div
      have hC_div : M ∈ (f k).properDivisors := by
        rw [h_fk]
        apply h_prop_mul (6 * M) M 6 (by ring) (by decide) h_M_pos
      have hAll : ∀ y ∈ (f k).properDivisors, y = 3 * M ∨ y = 2 * M ∨ y ≤ M := by
        intro y hy
        rw [h_fk] at hy
        rcases h_prop2 (6 * M) y hy with ⟨d, hd1, hd2⟩
        have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | hd
        .
          left; have : 6 * M = y * 2 := hd2; omega
        .
          right; left; have : 6 * M = y * 3 := hd2; omega
        .
          exfalso
          have hzd : 6 * M = y * 4 := hd2
          have hc : 13 ^ A * m = 2 * (y - M) := by omega
          exact hM_no2 A (y - M) hc
        .
          exfalso
          have hzd : 6 * M = y * 5 := hd2
          have hc : 13 ^ A * m = 5 * (y - M) := by omega
          exact hM_no5 A (y - M) hc
        .
          right; right
          have h_le : y * 6 ≤ y * d := Nat.mul_le_mul_left y hd
          have hz : y * d = 6 * M := hd2.symm
          rw [hz] at h_le
          omega
      let L := (f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2)
      have hs : L.Pairwise (fun a b => a ≥ b) := by
        exact
          imo_2025_p4_7_13 A m
            (fun (k : ℕ) ↦ (6 : ℕ) * (12 : ℕ) ^ (A - min k A) * (13 : ℕ) ^ min k A * m) rfl k L rfl
      have hn : L.Nodup := by exact imo_2025_p4_7_14 f k L rfl hs
      have hAll_L : ∀ y ∈ L, y = 3 * M ∨ y = 2 * M ∨ y ≤ M := by
        intro y hy; rw [Finset.mem_sort] at hy; exact hAll y hy
      have hh_eval := h_list_prop L (3 * M) (2 * M) M hs hn
        (by omega)
        (by omega)
        (by rw [Finset.mem_sort]; exact hA_div)
        (by rw [Finset.mem_sort]; exact hB_div)
        (by rw [Finset.mem_sort]; exact hC_div)
        hAll_L
      rcases hh_eval with ⟨h_len, h0, h1, h2⟩
      have h_sum : 3 * M + 2 * M + M = 6 * M := by omega
      have h_get : L[0]! + L[1]! + L[2]! = 6 * M := by rw [h0, h1, h2]; exact h_sum
      rw [← h_fk1] at h_get
      exact ⟨h_len, h_get.symm⟩
  refine ⟨f, ?_, ?_, ?_, h_f0⟩
  .
    intro k; exact h_f_pos k
  .
    intro k
    have h_len := (h_main k).1
    have h_card : ((f k).properDivisors.sort (fun x1 x2 => x1 ≥ x2)).length = (f k).properDivisors.card := Finset.length_sort _
    omega
  .
    intro k; exact (h_main k).2

lemma imo_2025_p4_3_1 (x : ℕ) :
  List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) := by
  exact Finset.sort_sorted _ _

lemma imo_2025_p4_3_0 (x : ℕ)
  (h_len : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2).length ≥ (3 : ℕ)) :
  ∃ (a : ℕ) (b : ℕ) (c : ℕ) (tail : List ℕ), (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: b :: c :: tail := by
  have hl : ∃ L, L = (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) := ⟨_, rfl⟩
  rcases hl with ⟨L, h_def⟩
  have h_len_L : L.length ≥ 3 := by
    rw [h_def]
    exact h_len
  have h2 : L.length > 0 := by
    omega
  have h3 : L ≠ [] := by
    intro h_eq
    rw [h_eq] at h2
    change 0 > 0 at h2
    omega
  have h4 : ∃ a T1, L = a :: T1 := by
    cases L with
    | nil =>
      change 0 ≥ 3 at h_len_L
      omega
    | cons hd tl =>
      exact ⟨hd, tl, rfl⟩
  rcases h4 with ⟨a, T1, hL_eq⟩
  have h5 : L.length = 1 + T1.length := by
    rw [hL_eq]
    simp [List.length]
    omega
  have h6 : 1 + T1.length ≥ 3 := by
    omega
  have h7 : T1.length ≥ 2 := by
    omega
  have h8 : T1.length > 0 := by
    omega
  have h9 : T1 ≠ [] := by
    intro h_eq
    rw [h_eq] at h8
    change 0 > 0 at h8
    omega
  have h10 : ∃ b T2, T1 = b :: T2 := by
    cases T1 with
    | nil =>
      change 0 ≥ 2 at h7
      omega
    | cons hd tl =>
      exact ⟨hd, tl, rfl⟩
  rcases h10 with ⟨b, T2, hT1_eq⟩
  have h11 : T1.length = 1 + T2.length := by
    rw [hT1_eq]
    simp [List.length]
    omega
  have h12 : 1 + T2.length ≥ 2 := by
    omega
  have h13 : T2.length ≥ 1 := by
    omega
  have h14 : T2.length > 0 := by
    omega
  have h15 : T2 ≠ [] := by
    intro h_eq
    rw [h_eq] at h14
    change 0 > 0 at h14
    omega
  have h16 : ∃ c T3, T2 = c :: T3 := by
    cases T2 with
    | nil =>
      change 0 ≥ 1 at h13
      omega
    | cons hd tl =>
      exact ⟨hd, tl, rfl⟩
  rcases h16 with ⟨c, T3, hT2_eq⟩
  have h17 : T1 = b :: c :: T3 := by
    rw [hT1_eq, hT2_eq]
  have h18 : L = a :: b :: c :: T3 := by
    rw [hL_eq, h17]
  have h19 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: b :: c :: T3 := by
    rw [← h_def]
    exact h18
  exact ⟨a, b, c, T3, h19⟩

lemma imo_2025_p4_3
  (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 : ∀ (x : ℕ),
    (3 : ℕ) ≤ x.properDivisors.card →
      ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
        (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (step2 : ∀ (x : ℕ), Odd x → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∧ (105 : ℕ) * f x ≤ (71 : ℕ) * x)
  (step3_1 : ∀ (x : ℕ), (12 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → (12 : ℕ) * f x = (13 : ℕ) * x) :
  ∀ (x m : ℕ), x = (6 : ℕ) * m → Odd m → m.Coprime (10 : ℕ) → (3 : ℕ) ≤ x.properDivisors.card → f x = x := by
  intro x m hx hm h_coprime h_card
  obtain ⟨k, hk⟩ := hm
  have hm1 : m ≥ 1 := by
    rw [hk]
    omega
  have hx_eq : x = 4 * (3 * k + 1) + 2 := by
    rw [hx, hk]
    omega
  have hx_mod4 : x % 4 = 2 := by
    omega
  have h4_ndvd : ¬ (4 ∣ x) := by
    rintro ⟨c, hc_eq⟩
    omega
  have h5_ndvd : ¬ (5 ∣ x) := by
    intro h
    have hx5_eq : x.gcd 5 = 1 := by
      have hm5 : Nat.Coprime m 5 := Nat.Coprime.coprime_dvd_right (by decide) h_coprime
      have h65 : Nat.Coprime 6 5 := by decide
      have h_mul : Nat.Coprime (6 * m) 5 := Nat.Coprime.mul h65 hm5
      rw [← hx] at h_mul
      exact h_mul
    have h_gcd : 5 ∣ x.gcd 5 := Nat.dvd_gcd h (dvd_refl 5)
    rw [hx5_eq] at h_gcd
    have h_le: 5 ≤ 1 := Nat.le_of_dvd (by decide) h_gcd
    omega
  have hx2 : x / 2 = 3 * m := by rw [hx]; omega
  have hx3 : x / 3 = 2 * m := by rw [hx]; omega
  have hx6 : x / 6 = m := by rw [hx]; omega
  have hm_pos : m > 0 := by omega
  have h_bound1 : 6 * m > 3 * m := by omega
  have h_bound2 : 3 * m > 2 * m := by omega
  have h_bound3 : 2 * m > m := by omega
  have h_mem2 : x / 2 ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    have hdvd : x / 2 ∣ x := ⟨2, by rw [hx2, hx]; omega⟩
    exact ⟨hdvd, by omega⟩
  have h_mem3 : x / 3 ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    have hdvd : x / 3 ∣ x := ⟨3, by rw [hx3, hx]; omega⟩
    exact ⟨hdvd, by omega⟩
  have h_mem6 : x / 6 ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    have hdvd : x / 6 ∣ x := ⟨6, by rw [hx6, hx]; omega⟩
    exact ⟨hdvd, by omega⟩
  have h_len : (x.properDivisors.sort (· ≥ ·)).length ≥ 3 := by
    rw [Finset.length_sort]
    exact h_card
  obtain ⟨a, b, c, tail, hL_eq⟩ : ∃ a b c tail, (x.properDivisors.sort (· ≥ ·)) = a :: b :: c :: tail := by
    exact imo_2025_p4_3_0 x h_len
  have hf_abc : f x = a + b + c := by
    have h_f_eval : f x = (x.properDivisors.sort (· ≥ ·))[(0:ℕ)]! + (x.properDivisors.sort (· ≥ ·))[(1:ℕ)]! + (x.properDivisors.sort (· ≥ ·))[(2:ℕ)]! := congr_fun h_f x
    rw [h_f_eval, hL_eq]
    rfl
  have hL_sorted : (x.properDivisors.sort (· ≥ ·)).Pairwise (· ≥ ·) := by
    exact imo_2025_p4_3_1 x
  have h_pairwise : (a :: b :: c :: tail).Pairwise (· ≥ ·) := by rw [← hL_eq]; exact hL_sorted
  have p1 : (∀ y ∈ b :: c :: tail, a ≥ y) ∧ (b :: c :: tail).Pairwise (· ≥ ·) := List.pairwise_cons.mp h_pairwise
  have h_ab : a ≥ b := p1.1 b (by simp)
  have h_ac : a ≥ c := p1.1 c (by simp)
  have h_a_tail : ∀ y ∈ tail, a ≥ y := fun y hy => p1.1 y (by simp [hy])
  have p2 : (∀ y ∈ c :: tail, b ≥ y) ∧ (c :: tail).Pairwise (· ≥ ·) := List.pairwise_cons.mp p1.2
  have h_bc : b ≥ c := p2.1 c (by simp)
  have h_b_tail : ∀ y ∈ tail, b ≥ y := fun y hy => p2.1 y (by simp [hy])
  have p3 : (∀ y ∈ tail, c ≥ y) ∧ tail.Pairwise (· ≥ ·) := List.pairwise_cons.mp p2.2
  have h_c_tail : ∀ y ∈ tail, c ≥ y := fun y hy => p3.1 y hy
  have hl2 : x / 2 ∈ x.properDivisors.sort (· ≥ ·) := by
    rw [Finset.mem_sort]
    exact h_mem2
  have hl3 : x / 3 ∈ x.properDivisors.sort (· ≥ ·) := by
    rw [Finset.mem_sort]
    exact h_mem3
  have hl6 : x / 6 ∈ x.properDivisors.sort (· ≥ ·) := by
    rw [Finset.mem_sort]
    exact h_mem6
  have mem_eq : ∀ y, y ∈ x.properDivisors.sort (· ≥ ·) ↔ y = a ∨ y = b ∨ y = c ∨ y ∈ tail := by
    intro y
    rw [hL_eq]
    simp only [List.mem_cons]
  have ha2 : a ≥ x / 2 := by
    rcases (mem_eq (x / 2)).mp hl2 with rfl | rfl | rfl | h
    .
      omega
    .
      exact h_ab
    .
      exact h_ac
    .
      exact h_a_tail (x / 2) h
  have hb3 : b ≥ x / 3 := by
    rcases (mem_eq (x / 3)).mp hl3 with rfl | rfl | rfl | h
    .
      omega
    .
      omega
    .
      exact h_bc
    .
      exact h_b_tail (x / 3) h
  have hc6 : c ≥ x / 6 := by
    rcases (mem_eq (x / 6)).mp hl6 with rfl | rfl | rfl | h
    .
      omega
    .
      omega
    .
      omega
    .
      exact h_c_tail (x / 6) h
  have h_sum_frac : x / 2 + x / 3 + x / 6 = x := by
    rw [hx2, hx3, hx6, hx]
    omega
  have h_f_ge : f x ≥ x := by
    rw [hf_abc]
    omega
  have h_step1_eval := step1 x h_card
  obtain ⟨q1, q2, q3, h_ands⟩ := h_step1_eval
  have hq1_gt1 : 1 < q1 := h_ands.1
  have hq12 : q1 < q2 := h_ands.2.1
  have hq23 : q2 < q3 := h_ands.2.2.1
  have hq1_dvd : q1 ∣ x := h_ands.2.2.2.1
  have hq2_dvd : q2 ∣ x := h_ands.2.2.2.2.1
  have hq3_dvd : q3 ∣ x := h_ands.2.2.2.2.2.1
  have hf_q : f x = x / q1 + x / q2 + x / q3 := h_ands.2.2.2.2.2.2
  have hq1_ge : q1 ≥ 2 := by omega
  have hq2_ge : q2 ≥ 3 := by omega
  have hq3_ge : q3 ≥ 4 := by omega
  have hq3_neq4 : q3 ≠ 4 := by
    rintro rfl
    exact h4_ndvd hq3_dvd
  have hq3_neq5 : q3 ≠ 5 := by
    rintro rfl
    exact h5_ndvd hq3_dvd
  have hq3_ge6 : q3 ≥ 6 := by omega
  have h_div_le (q c m_c : ℕ) (hq : q ∣ x) (hq_ge : q ≥ c) (hx_c : x / c = m_c) (hc : c * m_c = x) (hc_pos : c > 0) : x / q ≤ x / c := by
    rw [hx_c]
    rcases Nat.lt_or_ge (x / q) (m_c + 1) with h_lt | h_ge
    .
      omega
    .
      have h_prod1 : (m_c + 1) * c ≤ (m_c + 1) * q := Nat.mul_le_mul_left (m_c + 1) hq_ge
      have h_prod2 : (m_c + 1) * q ≤ (x / q) * q := Nat.mul_le_mul_right q h_ge
      have h_prod : (m_c + 1) * c ≤ (x / q) * q := Nat.le_trans h_prod1 h_prod2
      have h_div : (x / q) * q = x := Nat.div_mul_cancel hq
      rw [h_div] at h_prod
      have h_expand : (m_c + 1) * c = m_c * c + c := by ring
      have h_hc_comm : m_c * c = c * m_c := by ring
      rw [h_hc_comm, hc] at h_expand
      rw [h_expand] at h_prod
      omega
  have hc2 : 2 * (3 * m) = x := by omega
  have hc3 : 3 * (2 * m) = x := by omega
  have hc6 : 6 * m = x := by omega
  have h_frac1 : x / q1 ≤ x / 2 := h_div_le q1 2 (3 * m) hq1_dvd hq1_ge hx2 hc2 (by decide)
  have h_frac2 : x / q2 ≤ x / 3 := h_div_le q2 3 (2 * m) hq2_dvd hq2_ge hx3 hc3 (by decide)
  have h_frac3 : x / q3 ≤ x / 6 := h_div_le q3 6 m hq3_dvd hq3_ge6 hx6 hc6 (by decide)
  have h_frac_sum : x / q1 + x / q2 + x / q3 ≤ x / 2 + x / 3 + x / 6 := by omega
  have h_f_le : f x ≤ x := by
    rw [hf_q]
    calc
      x / q1 + x / q2 + x / q3 ≤ x / 2 + x / 3 + x / 6 := h_frac_sum
      _ = x := h_sum_frac
  show f x = x
  omega

lemma imo_2025_p4_6_3 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (x : ℕ)
  (h4 : (4 : ℕ) ∣ x)
  (h3_not : ¬(3 : ℕ) ∣ x)
  (hcard : (3 : ℕ) ≤ x.properDivisors.card)
  (hx0 : (0 : ℕ) < x)
  (h_list0 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! = x / (2 : ℕ))
  (h_list1 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! = x / (4 : ℕ))
  (q1 q2 q3 : ℕ)
  (hq1_1 : (1 : ℕ) < q1)
  (hq1_q2 : q1 < q2)
  (hq2_q3 : q2 < q3)
  (hq1_x : q1 ∣ x)
  (hq2_x : q2 ∣ x)
  (hq3_x : q3 ∣ x)
  (hf_eq : f x = x / q1 + x / q2 + x / q3)
  (hq1_2 : q1 = (2 : ℕ)) :
  q2 = (4 : ℕ) :=
by
  let L := x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2
  have step1 : L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! = x / q1 + x / q2 + x / q3 := by
    have h_f_eval : f x = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := congrFun h_f x
    rw [h_f_eval] at hf_eq
    exact hf_eq
  have step2 : L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! = x / 2 + x / q2 + x / q3 := by
    rw [step1, hq1_2]
  have step4 : x / 4 + L[(2:ℕ)]! = x / q2 + x / q3 := by
    have step3 : x / 2 + x / 4 + L[(2:ℕ)]! = x / 2 + x / q2 + x / q3 := by
      calc x / 2 + x / 4 + L[(2:ℕ)]! = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := by rw [h_list0, h_list1]
      _ = x / 2 + x / q2 + x / q3 := step2
    omega
  have hq2_ge_4 : 4 ≤ q2 := by
    have hq2_gt_2 : 2 < q2 := by omega
    have hq2_ge_3 : 3 ≤ q2 := by omega
    have hq2_ne_3 : q2 ≠ 3 := by
      intro h_eq
      have h3_div : 3 ∣ x := by
        have : 3 = q2 := h_eq.symm
        rw [this]
        exact hq2_x
      exact h3_not h3_div
    omega
  have h_len : 3 ≤ L.length := by
    have h_len_eq : L.length = x.properDivisors.card := Finset.length_sort _
    omega
  have HL : ∃ L0 L1 L2 tail, L = L0 :: L1 :: L2 :: tail := by
    rcases L with _ | ⟨L0, _ | ⟨L1, _ | ⟨L2, tail⟩⟩⟩
    .
      have : ([] : List ℕ).length = 0 := rfl; omega
    .
      have : [L0].length = 1 := rfl; omega
    .
      have : [L0, L1].length = 2 := rfl; omega
    .
      exact ⟨L0, L1, L2, tail, rfl⟩
  obtain ⟨L0, L1, L2, tail, hL_eq⟩ := HL
  have hL0 : L[(0 : ℕ)]! = L0 := by rw [hL_eq]; rfl
  have hL1 : L[(1 : ℕ)]! = L1 := by rw [hL_eq]; rfl
  have hL2 : L[(2 : ℕ)]! = L2 := by rw [hL_eq]; rfl
  have H_pw_rw : List.Pairwise (fun a b => a ≥ b) (L0 :: L1 :: L2 :: tail) := by
    have H_pw : (x.properDivisors.sort (fun a b => a ≥ b)).Pairwise (fun a b => a ≥ b) := Finset.pairwise_sort _ _
    have h_sub : x.properDivisors.sort (fun a b => a ≥ b) = L0 :: L1 :: L2 :: tail := hL_eq
    rw [h_sub] at H_pw
    exact H_pw
  have H_Nodup_rw : List.Nodup (L0 :: L1 :: L2 :: tail) := by
    have H_nd : (x.properDivisors.sort (fun a b => a ≥ b)).Nodup := Finset.sort_nodup _ _
    have h_sub : x.properDivisors.sort (fun a b => a ≥ b) = L0 :: L1 :: L2 :: tail := hL_eq
    rw [h_sub] at H_nd
    exact H_nd
  have step12 : ∀ d ∈ x.properDivisors, d < L[(1 : ℕ)]! → d ≤ L[(2 : ℕ)]! := by
    intro d hd hd_lt
    have hd_in_L : d ∈ L0 :: L1 :: L2 :: tail := by
      have hdL : d ∈ x.properDivisors.sort (fun a b => a ≥ b) := (Finset.mem_sort _).mpr hd
      have h_sub : x.properDivisors.sort (fun a b => a ≥ b) = L0 :: L1 :: L2 :: tail := hL_eq
      rw [← h_sub]
      exact hdL
    simp only [List.mem_cons] at hd_in_L
    rcases hd_in_L with hd_0 | hd_1 | hd_2 | hd_tail
    .
      have : d = L0 := hd_0
      have h_L1_in : L1 ∈ L1 :: L2 :: tail := by simp
      have pw1 := List.pairwise_cons.mp H_pw_rw
      have h_L1_le_L0 : L1 ≤ L0 := pw1.1 L1 h_L1_in
      have h_L0_lt_L1 : L0 < L1 := by
        calc L0 = d := this.symm
        _ < L[(1 : ℕ)]! := hd_lt
        _ = L1 := hL1
      omega
    .
      have : d = L1 := hd_1
      have h_L1_lt_L1 : L1 < L1 := by
        calc L1 = d := this.symm
        _ < L[(1 : ℕ)]! := hd_lt
        _ = L1 := hL1
      omega
    .
      have : d = L2 := hd_2
      calc d = L2 := this
      _ = L[(2 : ℕ)]! := hL2.symm
      _ ≤ L[(2 : ℕ)]! := le_rfl
    .
      have pw1 := List.pairwise_cons.mp H_pw_rw
      have pw2 := List.pairwise_cons.mp pw1.2
      have pw3 := List.pairwise_cons.mp pw2.2
      have h_d_le_L2 : d ≤ L2 := pw3.1 d hd_tail
      calc d ≤ L2 := h_d_le_L2
      _ = L[(2 : ℕ)]! := hL2.symm
  have step14 : x / q3 < x / q2 := by
    obtain ⟨k2, hk2⟩ := hq2_x
    obtain ⟨k3, hk3⟩ := hq3_x
    have h_q2_pos : 0 < q2 := by omega
    have h_q3_pos : 0 < q3 := by omega
    have h_div_2 : x / q2 = k2 := by
      rw [hk2]
      exact Nat.mul_div_cancel_left k2 h_q2_pos
    have h_div_3 : x / q3 = k3 := by
      rw [hk3]
      exact Nat.mul_div_cancel_left k3 h_q3_pos
    have hk2_pos : 0 < k2 := by
      by_contra h
      have : k2 = 0 := by omega
      have : x = 0 := by rw [hk2, this, mul_zero]
      omega
    have h_k3_lt_k2 : k3 < k2 := by
      by_contra h_le
      have : k2 ≤ k3 := by omega
      have h1 : q2 * k2 < q3 * k2 := Nat.mul_lt_mul_of_pos_right hq2_q3 hk2_pos
      have h2 : q3 * k2 ≤ q3 * k3 := Nat.mul_le_mul_left q3 this
      have hk_eq : q2 * k2 = q3 * k3 := by
        calc q2 * k2 = x := hk2.symm
        _ = q3 * k3 := hk3
      omega
    rw [h_div_2, h_div_3]
    exact h_k3_lt_k2
  have step17 : L[(2 : ℕ)]! < x / 4 := by
    have h_L2_in : L2 ∈ L2 :: tail := by simp
    have pw1 := List.pairwise_cons.mp H_pw_rw
    have pw2 := List.pairwise_cons.mp pw1.2
    have h_L2_le_L1 : L2 ≤ L1 := pw2.1 L2 h_L2_in
    have nd1 := List.pairwise_cons.mp H_Nodup_rw
    have nd2 := List.pairwise_cons.mp nd1.2
    have h_L1_neq_L2 : L1 ≠ L2 := nd2.1 L2 h_L2_in
    have h_L2_lt_L1 : L2 < L1 := by
      have h_not_eq : L2 ≠ L1 := h_L1_neq_L2.symm
      omega
    have h_L2_lt_x_4 : L2 < x / 4 := by
      calc L2 < L1 := h_L2_lt_L1
      _ = L[(1 : ℕ)]! := hL1.symm
      _ = x / 4 := h_list1
    rw [hL2]
    exact h_L2_lt_x_4
  have step21 : ¬ (q2 > 4) := by
    intro h_q2_gt_4
    have step9 : 5 ≤ q2 := h_q2_gt_4
    have step10 : x / q2 < x / 4 := by
      obtain ⟨k, hk⟩ := h4
      obtain ⟨k2, hk2⟩ := hq2_x
      have h4_pos : 0 < 4 := by omega
      have h_q2_pos : 0 < q2 := by omega
      have h_div4 : x / 4 = k := by
        rw [hk]
        exact Nat.mul_div_cancel_left k h4_pos
      have h_divq2 : x / q2 = k2 := by
        rw [hk2]
        exact Nat.mul_div_cancel_left k2 h_q2_pos
      rw [h_div4, h_divq2]
      by_contra h_ge
      have h_ge' : k ≤ k2 := by omega
      have hk_pos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        have : x = 0 := by rw [hk, this, mul_zero]
        omega
      have h_contra : x < x := by
        calc x = 4 * k := hk
        _ < 5 * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        _ ≤ q2 * k := Nat.mul_le_mul_right k step9
        _ ≤ q2 * k2 := Nat.mul_le_mul_left q2 h_ge'
        _ = x := hk2.symm
      omega
    have step11 : x / q2 ∈ x.properDivisors := by
      rw [Nat.mem_properDivisors]
      have h_div_dvd : x / q2 ∣ x := by
        obtain ⟨k2, hk2⟩ := hq2_x
        have h_q2_pos : 0 < q2 := by omega
        have h_divq2 : x / q2 = k2 := by
          rw [hk2]
          exact Nat.mul_div_cancel_left k2 h_q2_pos
        rw [h_divq2, hk2]
        exact ⟨q2, mul_comm q2 k2⟩
      have h_xq2_lt_x : x / q2 < x := by
        obtain ⟨k, hk⟩ := h4
        have h4_pos : 0 < 4 := by omega
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          have : x = 0 := by rw [hk, this, mul_zero]
          omega
        have h_div4 : x / 4 = k := by
          rw [hk]
          exact Nat.mul_div_cancel_left k h4_pos
        calc x / q2 < x / 4 := step10
        _ = k := h_div4
        _ < 4 * k := by omega
        _ = x := hk.symm
      exact ⟨h_div_dvd, h_xq2_lt_x⟩
    have step10_L : x / q2 < L[(1 : ℕ)]! := by
      calc x / q2 < x / 4 := step10
      _ = L[(1 : ℕ)]! := h_list1.symm
    have step13 : x / q2 ≤ L[(2 : ℕ)]! := step12 (x / q2) step11 step10_L
    have step15 : x / q3 < L[(2 : ℕ)]! := by
      calc x / q3 < x / q2 := step14
      _ ≤ L[(2 : ℕ)]! := step13
    have h_contra_eq : x / 4 + L[(2 : ℕ)]! = x / q2 + x / q3 := step4
    omega
  omega

lemma imo_2025_p4_6_1 (x : ℕ) (h4 : (4 : ℕ) ∣ x) (h3_not : ¬(3 : ℕ) ∣ x) (hcard : (3 : ℕ) ≤ x.properDivisors.card) (hx0 : (0 : ℕ) < x) (h_list0 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! = x / (2 : ℕ)) :
  (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! = x / (4 : ℕ) :=
by
  have hL_eq : ∃ a b c tail, x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: b :: c :: tail := by
    have hl : 3 ≤ (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)).length := by
      rw [Finset.length_sort]
      exact hcard
    generalize hL : (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)) = L at hl ⊢
    cases L with
    | nil =>
      have h_len : ([] : List ℕ).length = 0 := rfl
      rw [h_len] at hl
      omega
    | cons a L1 =>
      cases L1 with
      | nil =>
        have h_len : ([a] : List ℕ).length = 1 := rfl
        rw [h_len] at hl
        omega
      | cons b L2 =>
        cases L2 with
        | nil =>
          have h_len : ([a, b] : List ℕ).length = 2 := rfl
          rw [h_len] at hl
          omega
        | cons c tail => exact ⟨a, b, c, tail, rfl⟩
  rcases hL_eq with ⟨a, b, c, tail, hL_eq⟩
  have h_a_eq : a = x / 2 := by
    calc
      a = (a :: b :: c :: tail)[(0 : ℕ)]! := rfl
      _ = (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2))[(0 : ℕ)]! := by rw [←hL_eq]
      _ = x / 2 := h_list0
  have h_z_le : ∀ z ∈ x.properDivisors, z < x / 2 → z ≤ x / 4 := by
    intro z hz hz_lt
    rw [Nat.mem_properDivisors] at hz
    rcases hz with ⟨⟨k, hk⟩, hz_lt_x⟩
    have hz0 : 0 < z := by
      by_contra h_abs
      have : z = 0 := by omega
      have : x = 0 := by rw [this] at hk; omega
      omega
    have hk0 : 0 < k := by
      by_contra h_abs
      have : k = 0 := by omega
      have : x = 0 := by rw [this] at hk; omega
      omega
    have hk2 : 2 < k := by
      by_contra h_abs
      have : k ≤ 2 := by omega
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      .
        rw [mul_one] at hk; omega
      .
        omega
    have hk3 : k ≠ 3 := by
      intro h_eq
      have : 3 ∣ x := by
        use z
        rw [h_eq] at hk
        rw [hk]
        exact mul_comm z 3
      exact h3_not this
    have hk4 : 4 ≤ k := by omega
    have h_z4 : z * 4 ≤ x := by
      rw [hk]
      exact Nat.mul_le_mul_left z hk4
    omega
  have h_x4_mem : x / 4 ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    rcases h4 with ⟨m, hm⟩
    have hm0 : 0 < m := by omega
    refine ⟨?_, ?_⟩
    .
      use 4
      rw [hm]
      omega
    .
      rw [hm]
      omega
  have h_x4_in_list : x / 4 ∈ a :: b :: c :: tail := by
    rw [←hL_eq]
    rw [Finset.mem_sort (fun (x1 x2 : ℕ) => x1 ≥ x2)]
    exact h_x4_mem
  have h_pair : List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) (a :: b :: c :: tail) := by
    rw [←hL_eq]
    exact Finset.pairwise_sort _ _
  have ⟨h_a_ge, h_tail_pair⟩ := List.pairwise_cons.mp h_pair
  have ⟨h_b_ge, _⟩ := List.pairwise_cons.mp h_tail_pair
  have h_x4_le_b : x / 4 ≤ b := by
    have h_x4_lt_a : x / 4 < a := by
      rw [h_a_eq]
      rcases h4 with ⟨m, hm⟩
      have : 0 < m := by omega
      rw [hm]
      omega
    rw [List.mem_cons, List.mem_cons] at h_x4_in_list
    rcases h_x4_in_list with h_eq_a | h_eq_b | h_tail
    .
      exfalso; omega
    .
      omega
    .
      have h_b_ge_x4 : b ≥ x / 4 := by
        apply h_b_ge
        exact h_tail
      omega
  have h_nodup : List.Nodup (a :: b :: c :: tail) := by
    rw [←hL_eq]
    exact Finset.sort_nodup _ _
  have ⟨h_a_notin, _⟩ := List.nodup_cons.mp h_nodup
  have h_a_neq_b : a ≠ b := by
    intro h_eq
    have h_in : a ∈ b :: c :: tail := by
      rw [h_eq]
      rw [List.mem_cons]
      left
      rfl
    exact h_a_notin h_in
  have h_b_lt_a : b < a := by
    have h_b_le_a : a ≥ b := by
      apply h_a_ge
      rw [List.mem_cons]
      left
      rfl
    omega
  have h_b_le_x4 : b ≤ x / 4 := by
    have h_b_mem : b ∈ x.properDivisors := by
      have mem_list : b ∈ a :: b :: c :: tail := by
        rw [List.mem_cons, List.mem_cons]
        right
        left
        rfl
      rw [← hL_eq] at mem_list
      rw [Finset.mem_sort (fun (x1 x2 : ℕ) => x1 ≥ x2)] at mem_list
      exact mem_list
    have h_b_lt_x2 : b < x / 2 := by
      rw [← h_a_eq]
      exact h_b_lt_a
    exact h_z_le b h_b_mem h_b_lt_x2
  calc
    (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2))[(1 : ℕ)]! = (a :: b :: c :: tail)[(1 : ℕ)]! := by rw [hL_eq]
    _ = b := rfl
    _ = x / 4 := by omega

lemma imo_2025_p4_6_2 (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (x : ℕ)
  (h4 : (4 : ℕ) ∣ x)
  (h3_not : ¬(3 : ℕ) ∣ x)
  (hcard : (3 : ℕ) ≤ x.properDivisors.card)
  (hx0 : (0 : ℕ) < x)
  (h_list0 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! = x / (2 : ℕ))
  (h_list1 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! = x / (4 : ℕ))
  (q1 q2 q3 : ℕ)
  (hq1_1 : (1 : ℕ) < q1)
  (hq1_q2 : q1 < q2)
  (hq2_q3 : q2 < q3)
  (hq1_x : q1 ∣ x)
  (hq2_x : q2 ∣ x)
  (hq3_x : q3 ∣ x)
  (hf_eq : f x = x / q1 + x / q2 + x / q3) :
  q1 = (2 : ℕ) :=
by
  have h_step1 : f x = x / 2 + x / 4 + (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]! := by
    have h_f_eval : f x = (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]! := congrFun h_f x
    rw [h_f_eval, h_list0, h_list1]
  have h_step2 : x / 2 + x / 4 ≤ f x := by
    rw [h_step1]
    omega
  have h_step3 : x / 2 + x / 4 ≤ x / q1 + x / q2 + x / q3 := by
    have h_f_val : x / 2 + x / 4 ≤ f x := h_step2
    rw [hf_eq] at h_f_val
    exact h_f_val
  by_contra h_q1_ne_2
  have h_step5 : 3 ≤ q1 := by
    omega
  have h_step6 : q1 ≠ 3 := by
    intro h_eq_3
    have h_3_dvd : 3 ∣ x := by
      rw [← h_eq_3]
      exact hq1_x
    contradiction
  have h_step7 : 4 ≤ q1 := by
    omega
  have h_step8 : 5 ≤ q2 := by
    omega
  have h_step9 : 6 ≤ q3 := by
    omega
  have h_step10_1 : x / q1 ≤ x / 4 := by
    have h1 : q1 * (x / q1) = x := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hq1_x
    have h2 : 4 * (x / q1) ≤ q1 * (x / q1) := Nat.mul_le_mul_right (x / q1) h_step7
    omega
  have h_step10_2 : x / q2 ≤ x / 5 := by
    have h1 : q2 * (x / q2) = x := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hq2_x
    have h2 : 5 * (x / q2) ≤ q2 * (x / q2) := Nat.mul_le_mul_right (x / q2) h_step8
    omega
  have h_step10_3 : x / q3 ≤ x / 6 := by
    have h1 : q3 * (x / q3) = x := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hq3_x
    have h2 : 6 * (x / q3) ≤ q3 * (x / q3) := Nat.mul_le_mul_right (x / q3) h_step9
    omega
  have h_step11 : x / q1 + x / q2 + x / q3 ≤ x / 4 + x / 5 + x / 6 := by
    omega
  have h_step12_1 : 5 * (x / 5) ≤ x := by omega
  have h_step12_2 : 6 * (x / 6) ≤ x := by omega
  have h_step13 : 30 * (x / 5 + x / 6) = 6 * (5 * (x / 5)) + 5 * (6 * (x / 6)) := by
    omega
  have h_step14 : 30 * (x / 5 + x / 6) ≤ 11 * x := by
    calc 30 * (x / 5 + x / 6) = 6 * (5 * (x / 5)) + 5 * (6 * (x / 6)) := h_step13
      _ ≤ 6 * x + 5 * x := by omega
      _ = 11 * x := by omega
  have h_step15_dvd : 2 ∣ x := by
    rcases h4 with ⟨k, hk⟩
    exact ⟨2 * k, by omega⟩
  have h_step15 : 2 * (x / 2) = x := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel h_step15_dvd
  have h_step16 : 30 * (x / 2) = 15 * x := by
    calc 30 * (x / 2) = 15 * (2 * (x / 2)) := by omega
      _ = 15 * x := by rw [h_step15]
  have h_step17 : 11 * x < 15 * x := by
    omega
  have h_step18_1 : 30 * (x / 5 + x / 6) < 15 * x := by
    calc 30 * (x / 5 + x / 6) ≤ 11 * x := h_step14
      _ < 15 * x := h_step17
  have h_step18 : 30 * (x / 5 + x / 6) < 30 * (x / 2) := by
    calc 30 * (x / 5 + x / 6) < 15 * x := h_step18_1
      _ = 30 * (x / 2) := h_step16.symm
  have h_step19 : x / 5 + x / 6 < x / 2 := by
    omega
  have h_step20 : x / 4 + x / 5 + x / 6 < x / 2 + x / 4 := by
    omega
  have h_step21 : x / q1 + x / q2 + x / q3 < x / 2 + x / 4 := by
    calc x / q1 + x / q2 + x / q3 ≤ x / 4 + x / 5 + x / 6 := h_step11
      _ < x / 2 + x / 4 := h_step20
  have h_step22 : False := by
    omega
  exact h_step22

lemma imo_2025_p4_6_0_2 (x a : ℕ) (l' : List ℕ) (h_l : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: l') (ha_mem_l : a ∈ a :: l') :
  a ∈ x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2 :=
by
  rw [h_l]
  exact ha_mem_l

lemma imo_2025_p4_6_0_4_0 (x : ℕ) :
  List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :=
by
  exact Finset.sort_sorted _ _

lemma imo_2025_p4_6_0_4 (x : ℕ) (h4 : (4 : ℕ) ∣ x) (h3_not : ¬(3 : ℕ) ∣ x) (hcard : (3 : ℕ) ≤ x.properDivisors.card) (hx0 : (0 : ℕ) < x) (h2 : (2 : ℕ) ∣ x) (h_x_eq_2x2 : x = (2 : ℕ) * (x / (2 : ℕ))) (h_x2_lt : x / (2 : ℕ) < x) (h_x2_div : x / (2 : ℕ) ∣ x) (h_x2_mem : x / (2 : ℕ) ∈ x.properDivisors) (h_all_le : ∀ d ∈ x.properDivisors, d ≤ x / (2 : ℕ)) (a : ℕ) (l' : List ℕ) (h_l : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: l') (h_len : (a :: l').length = x.properDivisors.card) (ha_mem_l : a ∈ a :: l') (ha_mem_pd : a ∈ x.properDivisors) (h_a_le : a ≤ x / (2 : ℕ)) (h_x2_mem_l : x / (2 : ℕ) ∈ a :: l') :
  List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) (a :: l') := by
  rw [← h_l]
  exact imo_2025_p4_3_1 x

lemma imo_2025_p4_6_0_1 (x : ℕ) (h4 : (4 : ℕ) ∣ x) (h3_not : ¬(3 : ℕ) ∣ x) (hcard : (3 : ℕ) ≤ x.properDivisors.card) (hx0 : (0 : ℕ) < x) (h2 : (2 : ℕ) ∣ x) (h_x_eq_2x2 : x = (2 : ℕ) * (x / (2 : ℕ))) (h_x2_lt : x / (2 : ℕ) < x) (h_x2_div : x / (2 : ℕ) ∣ x) (h_x2_mem : x / (2 : ℕ) ∈ x.properDivisors) (h_all_le : ∀ d ∈ x.properDivisors, d ≤ x / (2 : ℕ)) (h_l : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = []) :
  [][(0 : ℕ)]! = x / (2 : ℕ) :=
by
  have step1 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = [] := h_l
  have step3 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2).length = x.properDivisors.card := by
    exact Finset.length_sort _
  have step4 : ([] : List ℕ).length = x.properDivisors.card := by
    calc ([] : List ℕ).length
      _ = (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2).length := by rw [step1]
      _ = x.properDivisors.card := step3
  have step5 : ([] : List ℕ).length = (0 : ℕ) := rfl
  have step6 : (0 : ℕ) = x.properDivisors.card := by
    calc (0 : ℕ)
      _ = ([] : List ℕ).length := step5.symm
      _ = x.properDivisors.card := step4
  have step7 : x.properDivisors.card = (0 : ℕ) := step6.symm
  have step8 : (3 : ℕ) ≤ x.properDivisors.card := hcard
  have step9 : (3 : ℕ) ≤ (0 : ℕ) := by
    calc (3 : ℕ)
      _ ≤ x.properDivisors.card := step8
      _ = (0 : ℕ) := step7
  have step10 : ∀ n : ℕ, n ≤ (0 : ℕ) → n = (0 : ℕ) := by
    intro n hn
    omega
  have step11 : (3 : ℕ) = (0 : ℕ) := step10 (3 : ℕ) step9
  have step12 : ¬((3 : ℕ) = (0 : ℕ)) := by decide
  have step13 : ((3 : ℕ) = (0 : ℕ)) ∧ ¬((3 : ℕ) = (0 : ℕ)) := And.intro step11 step12
  exfalso
  exact step13.right step13.left

lemma imo_2025_p4_6_0_0 (x : ℕ) (hx0 : (0 : ℕ) < x) (h2 : (2 : ℕ) ∣ x) (h_x_eq_2x2 : x = (2 : ℕ) * (x / (2 : ℕ))) :
  x / (2 : ℕ) ∣ x :=
by
  have step1 : x = 2 * (x / 2) := h_x_eq_2x2
  have step2 : ∀ a b : ℕ, a * b = b * a := mul_comm
  have step3 : 2 * (x / 2) = (x / 2) * 2 := step2 2 (x / 2)
  have step4 : ∀ a b c : ℕ, a = b → b = c → a = c := fun a b c hab hbc => Eq.trans hab hbc
  have step5 : x = (x / 2) * 2 := step4 x (2 * (x / 2)) ((x / 2) * 2) step1 step3
  have step6 : ∀ m n : ℕ, m ∣ n ↔ ∃ k : ℕ, n = m * k := fun m n => Iff.rfl
  have step7 : x / 2 ∣ x ↔ ∃ k : ℕ, x = (x / 2) * k := step6 (x / 2) x
  have step8 : ∃ k : ℕ, x = (x / 2) * k := Exists.intro 2 step5
  have step9 : x / 2 ∣ x := step7.mpr step8
  exact step9

lemma imo_2025_p4_6_0_5 (x a : ℕ) (l' : List ℕ) (h_a_eq_x2 : a = x / (2 : ℕ)) :
  (a :: l')[(0 : ℕ)]! = x / (2 : ℕ) :=
by
  have h_def : ∀ (e : ℕ) (L : List ℕ), (e :: L)[(0 : ℕ)]! = e :=
    fun e L => rfl
  have h_step3 : (a :: l')[(0 : ℕ)]! = a :=
    h_def a l'
  have h_step4 : a = x / (2 : ℕ) :=
    h_a_eq_x2
  have h_step6 : (a :: l')[(0 : ℕ)]! = x / (2 : ℕ) :=
    Eq.trans h_step3 h_step4
  exact h_step6

lemma imo_2025_p4_6_0_3 (x : ℕ) (h4 : (4 : ℕ) ∣ x) (h3_not : ¬(3 : ℕ) ∣ x) (hcard : (3 : ℕ) ≤ x.properDivisors.card) (hx0 : (0 : ℕ) < x) (h2 : (2 : ℕ) ∣ x) (h_x_eq_2x2 : x = (2 : ℕ) * (x / (2 : ℕ))) (h_x2_lt : x / (2 : ℕ) < x) (h_x2_div : x / (2 : ℕ) ∣ x) (h_x2_mem : x / (2 : ℕ) ∈ x.properDivisors) (h_all_le : ∀ d ∈ x.properDivisors, d ≤ x / (2 : ℕ)) (a : ℕ) (l' : List ℕ) (h_l : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: l') (h_len : (a :: l').length = x.properDivisors.card) (ha_mem_l : a ∈ a :: l') (ha_mem_pd : a ∈ x.properDivisors) (h_a_le : a ≤ x / (2 : ℕ)) :
  x / (2 : ℕ) ∈ a :: l' :=
by
  have step1 : x / (2 : ℕ) ∈ x.properDivisors := h_x2_mem
  have step3 : x / (2 : ℕ) ∈ x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) ↔ x / (2 : ℕ) ∈ x.properDivisors := by
    rw [Finset.mem_sort]
  have step4 : x / (2 : ℕ) ∈ x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) := step3.mpr step1
  have step5 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = a :: l' := h_l
  have step6 : x / (2 : ℕ) ∈ a :: l' := by
    have h : x / (2 : ℕ) ∈ x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) := step4
    rw [step5] at h
    exact h
  exact step6

lemma imo_2025_p4_6_0 (x : ℕ) (h4 : (4 : ℕ) ∣ x) (h3_not : ¬(3 : ℕ) ∣ x) (hcard : (3 : ℕ) ≤ x.properDivisors.card) (hx0 : (0 : ℕ) < x) :
  (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! = x / (2 : ℕ) := by
  have h2 : 2 ∣ x := dvd_trans ⟨2, rfl⟩ h4
  have h_x_eq_2x2 : x = 2 * (x / 2) := (Nat.mul_div_cancel' h2).symm
  have h_x2_lt : x / 2 < x := Nat.div_lt_self hx0 (by decide)
  have h_x2_div : x / 2 ∣ x := by exact imo_2025_p4_6_0_0 x hx0 h2 h_x_eq_2x2
  have h_x2_mem : x / 2 ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨h_x2_div, h_x2_lt⟩
  have h_all_le : ∀ d ∈ x.properDivisors, d ≤ x / 2 := by
    intro d hd
    obtain ⟨⟨m, hm⟩, hd_lt⟩ := Nat.mem_properDivisors.mp hd
    have hm_ge_2 : 2 ≤ m := by
      match m with
      | 0 => rw [mul_zero] at hm; omega
      | 1 => rw [mul_one] at hm; omega
      | m' + 2 => exact Nat.le_add_left 2 m'
    have h_x_ge : 2 * d ≤ x := by
      calc 2 * d ≤ m * d := Nat.mul_le_mul_right d hm_ge_2
           _ = d * m := mul_comm m d
           _ = x := hm.symm
    omega
  generalize h_l : x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) = l
  have h_len : l.length = x.properDivisors.card := by rw [← h_l, Finset.length_sort]
  match h_cases : l with
  | [] =>
    exact
      imo_2025_p4_6_0_1 x h4 h3_not hcard hx0 h2 h_x_eq_2x2 h_x2_lt h_x2_div h_x2_mem h_all_le h_l
  | a :: l' =>
    have ha_mem_l : a ∈ a :: l' := List.mem_cons.mpr (Or.inl rfl)
    have ha_mem_pd : a ∈ x.properDivisors := by
      have h_mem_sort : a ∈ x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) := by
        exact imo_2025_p4_6_0_2 x a l' h_l ha_mem_l
      rw [Finset.mem_sort] at h_mem_sort
      exact h_mem_sort
    have h_a_le : a ≤ x / 2 := h_all_le a ha_mem_pd
    have h_x2_mem_l : x / 2 ∈ a :: l' := by
      exact
        imo_2025_p4_6_0_3 x h4 h3_not hcard hx0 h2 h_x_eq_2x2 h_x2_lt h_x2_div h_x2_mem h_all_le a
          l' h_l h_len ha_mem_l ha_mem_pd (h_all_le a ha_mem_pd)
    have h_sorted_cons : (a :: l').Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) := by
      apply imo_2025_p4_6_0_4 x h4 h3_not hcard hx0 h2 h_x_eq_2x2 h_x2_lt h_x2_div h_x2_mem
        h_all_le a l' h_l h_len ha_mem_l ha_mem_pd (h_all_le a ha_mem_pd) h_x2_mem_l
    have h_x2_le_a : x / 2 ≤ a := by
      rcases List.mem_cons.mp h_x2_mem_l with rfl | h_mem
      .
        exact le_rfl
      .
        exact (List.pairwise_cons.mp h_sorted_cons).1 (x / 2) h_mem
    have h_a_eq_x2 : a = x / 2 := by omega
    exact h_a_eq_x2

lemma imo_2025_p4_6 (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 : ∀ (x : ℕ),
    (3 : ℕ) ≤ x.properDivisors.card →
      ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
        (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3) :
  ∀ (x : ℕ), (4 : ℕ) ∣ x → ¬(3 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → f x < x ∧ ¬(3 : ℕ) ∣ f x := by
  intro x h4 h3_not hcard
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => h3_not (h ▸ dvd_zero 3)
  have h_list0 : (x.properDivisors.sort (· ≥ ·))[(0 : ℕ)]! = x / 2 := by
    exact imo_2025_p4_6_0 x h4 h3_not hcard hx0
  have h_list1 : (x.properDivisors.sort (· ≥ ·))[(1 : ℕ)]! = x / 4 := by
    exact imo_2025_p4_6_1 x h4 h3_not hcard hx0 h_list0
  obtain ⟨q1, q2, q3, hq1_1, hq1_q2, hq2_q3, hq1_x, hq2_x, hq3_x, hf_eq⟩ := step1 x hcard
  have hq1_2 : q1 = 2 := by
    apply imo_2025_p4_6_2 f h_f x h4 h3_not hcard hx0 h_list0 h_list1 q1 q2 q3 hq1_1 hq1_q2 hq2_q3
      hq1_x hq2_x hq3_x hf_eq
  have hq2_4 : q2 = 4 := by
    apply imo_2025_p4_6_3 f h_f x h4 h3_not hcard hx0 h_list0 h_list1 q1 q2 q3 hq1_1 hq1_q2 hq2_q3
      hq1_x hq2_x hq3_x hf_eq hq1_2
  have hq1_ge2 : 2 ≤ q1 := by omega
  have h_not_3 : q2 ≠ 3 := by
    intro hc
    subst hc
    exact h3_not hq2_x
  have hq2_ge4 : 4 ≤ q2 := by omega
  have hq3_ge5 : 5 ≤ q3 := by omega
  have h_div1 : x / q1 ≤ x / 2 := by
    have h_mul : 2 * (x / q1) ≤ x := by
      calc 2 * (x / q1) ≤ q1 * (x / q1) := Nat.mul_le_mul_right (x / q1) hq1_ge2
      _ = (x / q1) * q1 := mul_comm _ _
      _ = x := Nat.div_mul_cancel hq1_x
    omega
  have h_div2 : x / q2 ≤ x / 4 := by
    have h_mul : 4 * (x / q2) ≤ x := by
      calc 4 * (x / q2) ≤ q2 * (x / q2) := Nat.mul_le_mul_right (x / q2) hq2_ge4
      _ = (x / q2) * q2 := mul_comm _ _
      _ = x := Nat.div_mul_cancel hq2_x
    omega
  have h_div3 : x / q3 ≤ x / 5 := by
    have h_mul : 5 * (x / q3) ≤ x := by
      calc 5 * (x / q3) ≤ q3 * (x / q3) := Nat.mul_le_mul_right (x / q3) hq3_ge5
      _ = (x / q3) * q3 := mul_comm _ _
      _ = x := Nat.div_mul_cancel hq3_x
    omega
  have h_fx_lt_x : f x < x := by
    have h_sum_lt : x / 2 + x / 4 + x / 5 < x := by omega
    have h_bound : x / q1 + x / q2 + x / q3 ≤ x / 2 + x / 4 + x / 5 := by omega
    rw [hf_eq]
    omega
  have h_not_3_div : ¬ 3 ∣ f x := by
    intro ⟨c, hc⟩
    have h_4_f_eq : 4 * f x = 3 * x + 4 * (x / q3) := by
      obtain ⟨k, hk⟩ := h4
      rw [hf_eq, hq1_2, hq2_4, hk]
      omega
    have h3_4_xq3 : 3 ∣ 4 * (x / q3) := by
      use 4 * c - x
      omega
    have h_coprime : Nat.Coprime 3 4 := by decide
    have h3_xq3 : 3 ∣ x / q3 := Nat.Coprime.dvd_of_dvd_mul_left h_coprime h3_4_xq3
    have h_xq3_div : x / q3 ∣ x := ⟨q3, (Nat.div_mul_cancel hq3_x).symm⟩
    exact h3_not (Nat.dvd_trans h3_xq3 h_xq3_div)
  exact ⟨h_fx_lt_x, h_not_3_div⟩

lemma imo_2025_p4_5_1 (m : ℕ) (h_not4_mid : ¬(4 : ℕ) ∣ m + m) (h_not3_mid : ¬(3 : ℕ) ∣ m + m) (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card) (h_m_odd : Odd m) (h_not3_m : ¬(3 : ℕ) ∣ m) (h_m_gt_1 : (1 : ℕ) < m) :
  m ≠ (1 : ℕ) := by
  have step2 : (1 : ℕ) < m := h_m_gt_1
  have step4 : (1 : ℕ) < m → (1 : ℕ) ≠ m := fun (h : (1 : ℕ) < m) => _root_.ne_of_lt h
  have step5 : (1 : ℕ) ≠ m := step4 step2
  have step7 : (1 : ℕ) ≠ m → m ≠ (1 : ℕ) := fun (h : (1 : ℕ) ≠ m) => Ne.symm h
  have step8 : m ≠ (1 : ℕ) := step7 step5
  exact step8

lemma imo_2025_p4_5_3_9 (p1 : ℕ) (h3_p13 : (3 : ℕ) ∣ p1 + (3 : ℕ)) :
  (3 : ℕ) ∣ p1 := by
  rcases h3_p13 with ⟨k, hk⟩
  have h_p1_nonneg : p1 ≥ 0 := by omega
  have h_p1_plus_3 : p1 + 3 ≥ 3 := by omega
  have h_3k_ge_3 : 3 * k ≥ 3 := by omega
  have h_k_ge_1 : k ≥ 1 := by omega
  have h_k_sub_1_nonneg : k - 1 ≥ 0 := by omega
  have h_p1_eq : p1 = 3 * k - 3 := by omega
  have h_p1_factored : p1 = 3 * (k - 1) := by omega
  have _h_div : (3 : ℕ) ∣ p1 := ⟨k - 1, h_p1_factored⟩
  omega

lemma imo_2025_p4_5_3_8 (f : ℕ → ℕ) (m : ℕ) (p1 : ℕ) (h_p1_div : p1 ∣ m) (h_eval : f (m + m) = m + (3 : ℕ) * (m / p1)) :
  f (m + m) = m / p1 * (p1 + (3 : ℕ)) := by
  have step2 : m / p1 * p1 = m := Nat.div_mul_cancel h_p1_div
  have step3_subst : m / p1 * p1 + (3 : ℕ) * (m / p1) = m + (3 : ℕ) * (m / p1) := by
    rw [step2]
  calc
    f (m + m) = m + (3 : ℕ) * (m / p1) := h_eval
    _ = m / p1 * p1 + (3 : ℕ) * (m / p1) := Eq.symm step3_subst
    _ = m / p1 * p1 + m / p1 * (3 : ℕ) := by rw [mul_comm (3 : ℕ) (m / p1)]
    _ = m / p1 * (p1 + (3 : ℕ)) := by rw [← mul_add]

lemma imo_2025_p4_5_3_7 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (h_eval : f (m + m) = m + (3 : ℕ) * (m / p1))
  (hp1_le_m : p1 ≤ m)
  (h_bound : (3 : ℕ) * (m / p1) < m + m) :
  f (m + m) < m + m := by
  have h2 : 0 < m := by
    have hz : 0 ≤ 1 := Nat.zero_le 1
    exact lt_of_le_of_lt hz h_m_gt_1
  have h3 : m = p1 * (m / p1) := by
    calc m = (m / p1) * p1 := (Nat.div_mul_cancel h_p1_div).symm
         _ = p1 * (m / p1) := Nat.mul_comm _ _
  have h4 : m / p1 = 0 → m = 0 := by
    intro h_assume
    calc
      m = p1 * (m / p1) := h3
      _ = p1 * 0 := by rw [h_assume]
      _ = 0 := Nat.mul_zero p1
  have h5_neq : m / p1 ≠ 0 := by
    intro h_assume
    have hm0 : m = 0 := h4 h_assume
    have contra : 0 < 0 := by
      calc
        0 < m := h2
        _ = 0 := hm0
    exact lt_irrefl 0 contra
  have h5 : 0 < m / p1 := Nat.pos_of_ne_zero h5_neq
  have h6 : (3 : ℕ) < p1 := by omega
  have h7 : (3 : ℕ) * (m / p1) < p1 * (m / p1) := Nat.mul_lt_mul_of_pos_right h6 h5
  have h8 : (3 : ℕ) * (m / p1) < m := by
    calc
      (3 : ℕ) * (m / p1) < p1 * (m / p1) := h7
      _ = m := h3.symm
  have h9 : m + (3 : ℕ) * (m / p1) < m + m := by omega
  rw [h_eval]
  exact h9

lemma imo_2025_p4_5_3_5_0_1 (m p1 : ℕ) (h : (m + m) / ((2 : ℕ) * p1) ≤ (0 : ℕ)) :
  (m + m) / ((2 : ℕ) * p1) = (0 : ℕ) := by
  exact Nat.eq_zero_of_le_zero h

lemma imo_2025_p4_5_3_5_0_0 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (m : ℕ)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (h_no_div_between : ∀ (d : ℕ), d ∣ m + m → (2 : ℕ) < d → d < p1 → False)
  (step13_div : (2 : ℕ) * p1 ∣ m + m)
  (step14_gt : p1 < (2 : ℕ) * p1)
  (div1 : (2 : ℕ) ∣ m + m)
  (div2 : p1 ∣ m + m)
  (le_first : ∀ (l : List ℕ), List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) l → ∀ x ∈ l, x ≤ l[(0 : ℕ)]!)
  (le_second : ∀ (l : List ℕ), List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) l → ∀ x ∈ l, x ≠ l[(0 : ℕ)]! → x ≤ l[(1 : ℕ)]!)
  (le_third :
    ∀ (l : List ℕ),
      List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) l → ∀ x ∈ l, x ≠ l[(0 : ℕ)]! → x ≠ l[(1 : ℕ)]! → x ≤ l[(2 : ℕ)]!) :
  (m + m) / (2 : ℕ) + (m + m) / p1 + (m + m) / ((2 : ℕ) * p1) ≤ f (m + m) := by
  let l := (m + m).properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)
  have h_f_eq : f (m + m) = l[(0 : ℕ)]! + l[(1 : ℕ)]! + l[(2 : ℕ)]! := by rw [h_f]
  let d1 := (m + m) / (2 : ℕ)
  let d2 := (m + m) / p1
  let d3 := (m + m) / ((2 : ℕ) * p1)
  have h_m_pos : m + m > 0 := by omega
  have h_mem_l : ∀ (k : ℕ), k ∣ m + m → 1 < k → (m + m) / k ∈ l := by
    intro k h_dvd h_gt
    dsimp [l]
    rw [Finset.mem_sort, Nat.mem_properDivisors]
    exact ⟨⟨k, (Nat.div_mul_cancel h_dvd).symm⟩, Nat.div_lt_self h_m_pos h_gt⟩
  have hd1_mem : d1 ∈ l := h_mem_l 2 div1 (by omega)
  have hd2_mem : d2 ∈ l := h_mem_l p1 div2 (by omega)
  have hd3_mem : d3 ∈ l := h_mem_l (2 * p1) step13_div (by omega)
  have h_sort : List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) l := by
    dsimp [l]
    apply Finset.pairwise_sort
  have hd1_le : d1 ≤ l[(0 : ℕ)]! := le_first l h_sort d1 hd1_mem
  have h_div_lt : ∀ (a b : ℕ), a ∣ m + m → b ∣ m + m → 0 < b → b < a → (m + m) / a < (m + m) / b := by
    intro a b ha hb hb_pos hba
    have h1 : (m + m) / a * a = m + m := Nat.div_mul_cancel ha
    have h2 : (m + m) / b * b = m + m := Nat.div_mul_cancel hb
    have qa_pos : 0 < (m + m) / a := Nat.div_pos (Nat.le_of_dvd h_m_pos ha) (by omega)
    by_contra! h_ge
    have step1 : (m + m) / b * b ≤ ((m + m) / a) * b := Nat.mul_le_mul_right b h_ge
    have step2 : ((m + m) / a) * b < ((m + m) / a) * a := Nat.mul_lt_mul_of_pos_left hba qa_pos
    omega
  have h_d2_lt_d1 : d2 < d1 := h_div_lt p1 2 div2 div1 (by omega) (by omega)
  have hd2_lt_l0 : d2 < l[(0 : ℕ)]! := Nat.lt_of_lt_of_le h_d2_lt_d1 hd1_le
  have hd2_ne_l0 : d2 ≠ l[(0 : ℕ)]! := Nat.ne_of_lt hd2_lt_l0
  have hd2_le : d2 ≤ l[(1 : ℕ)]! := le_second l h_sort d2 hd2_mem hd2_ne_l0
  have h_d3_lt_d2 : d3 < d2 := h_div_lt (2 * p1) p1 step13_div div2 (by omega) step14_gt
  have hd3_lt_l1 : d3 < l[(1 : ℕ)]! := Nat.lt_of_lt_of_le h_d3_lt_d2 hd2_le
  have hd3_ne_l1 : d3 ≠ l[(1 : ℕ)]! := Nat.ne_of_lt hd3_lt_l1
  have hd3_lt_l0 : d3 < l[(0 : ℕ)]! := Nat.lt_trans h_d3_lt_d2 hd2_lt_l0
  have hd3_ne_l0 : d3 ≠ l[(0 : ℕ)]! := Nat.ne_of_lt hd3_lt_l0
  have hd3_le : d3 ≤ l[(2 : ℕ)]! := le_third l h_sort d3 hd3_mem hd3_ne_l0 hd3_ne_l1
  have h_sum_le : d1 + d2 + d3 ≤ l[(0 : ℕ)]! + l[(1 : ℕ)]! + l[(2 : ℕ)]! := by omega
  calc (m + m) / (2 : ℕ) + (m + m) / p1 + (m + m) / ((2 : ℕ) * p1) = d1 + d2 + d3 := rfl
    _ ≤ l[(0 : ℕ)]! + l[(1 : ℕ)]! + l[(2 : ℕ)]! := h_sum_le
    _ = f (m + m) := h_f_eq.symm

lemma imo_2025_p4_5_3_5_0 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (q1 q2 q3 : ℕ)
  (hq1_gt1 : (1 : ℕ) < q1)
  (hq1_lt_q2 : q1 < q2)
  (hq2_lt_q3 : q2 < q3)
  (hq1_div : q1 ∣ m + m)
  (hq2_div : q2 ∣ m + m)
  (hq3_div : q3 ∣ m + m)
  (hf_eq : f (m + m) = (m + m) / q1 + (m + m) / q2 + (m + m) / q3)
  (h_no_div_between : ∀ (d : ℕ), d ∣ m + m → (2 : ℕ) < d → d < p1 → False)
  (hq1 : q1 = (2 : ℕ))
  (hq2 : q2 = p1)
  (hq3_ge_p1 : p1 < q3)
  (k : ℕ)
  (hk : q3 = k + k)
  (hk_gt_1 : (1 : ℕ) < k)
  (hk_div_m : k ∣ m)
  (hk_ge_mmin : m.minFac ≤ k)
  (hk_ge_p1 : p1 ≤ k)
  (step1_eq : q3 = (2 : ℕ) * k)
  (step2_ineq : p1 ≤ k)
  (step3_ineq : (2 : ℕ) * p1 ≤ (2 : ℕ) * k)
  (step4_ineq : (2 : ℕ) * p1 ≤ q3)
  (step5_eq : m + m = (2 : ℕ) * m)
  (step13_div : (2 : ℕ) * p1 ∣ m + m)
  (step14_gt : p1 < (2 : ℕ) * p1) :
  q3 ≤ (2 : ℕ) * p1 := by
  have h_step4 : (m+m)/2 + (m+m)/p1 + (m+m)/(2*p1) ≤ f (m+m) := by
    have div1 : 2 ∣ m + m := by rw [←hq1]; exact hq1_div
    have div2 : p1 ∣ m + m := by rw [←hq2]; exact hq2_div
    have le_first : ∀ (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (x : ℕ), x ∈ l → x ≤ l[(0 : ℕ)]! := by
      intro l hl x hx
      rcases l with _ | ⟨x0, tail⟩
      .
        cases hx
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h_in
        .
          exact Nat.le_refl _
        .
          rw [List.pairwise_cons] at hl
          exact hl.1 x h_in
    have le_second : ∀ (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (x : ℕ), x ∈ l → x ≠ l[(0 : ℕ)]! → x ≤ l[(1 : ℕ)]! := by
      intro l hl x hx h_ne0
      rcases l with _ | ⟨x0, _ | ⟨x1, tail⟩⟩
      .
        cases hx
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h_in
        .
          simp_all
        .
          cases h_in
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | h_in
        .
          simp_all
        .
          exact Nat.le_refl _
        .
          rw [List.pairwise_cons] at hl
          have hl2 := hl.2
          rw [List.pairwise_cons] at hl2
          exact hl2.1 x h_in
    have le_third : ∀ (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (x : ℕ), x ∈ l → x ≠ l[(0 : ℕ)]! → x ≠ l[(1 : ℕ)]! → x ≤ l[(2 : ℕ)]! := by
      intro l hl x hx h_ne0 h_ne1
      rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, tail⟩⟩⟩
      .
        cases hx
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h_in
        .
          simp_all
        .
          cases h_in
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | h_in
        .
          simp_all
        .
          simp_all
        .
          cases h_in
      .
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | h_in
        .
          simp_all
        .
          simp_all
        .
          exact Nat.le_refl _
        .
          rw [List.pairwise_cons] at hl
          have hl2 := hl.2
          rw [List.pairwise_cons] at hl2
          have hl3 := hl2.2
          rw [List.pairwise_cons] at hl3
          exact hl3.1 x h_in
    let R := fun (x1 x2 : ℕ) => x1 ≥ x2
    let L := (m+m).properDivisors.sort R
    exact
      imo_2025_p4_5_3_5_0_0 f h_f m h_card h_m_odd h_m_gt_1 p1 h_p1 h_m_ne_one h_p1_prime h_p1_div
        h_p1_odd h_p1_ge_5 h_2m h_no_div_between step13_div step14_gt div1 div2 le_first le_second
        le_third
  have h_step5 : (m+m)/2 + (m+m)/p1 + (m+m)/(2*p1) ≤ (m+m)/2 + (m+m)/p1 + (m+m)/q3 := by
    calc (m+m)/2 + (m+m)/p1 + (m+m)/(2*p1) ≤ f (m+m) := h_step4
         _ = (m+m)/q1 + (m+m)/q2 + (m+m)/q3 := hf_eq
         _ = (m+m)/2 + (m+m)/p1 + (m+m)/q3 := by rw [hq1, hq2]
  have h_step6 : (m+m)/(2*p1) ≤ (m+m)/q3 := by omega
  have h_step7 : q3 ≤ 2 * p1 := by
    by_contra! h_gt
    have h_a_pos : 0 < (m+m)/(2*p1) := by
      by_contra! h
      have ha_eq : (m+m)/(2*p1) = 0 := by exact imo_2025_p4_5_3_5_0_1 m p1 h
      have hc := Nat.div_mul_cancel step13_div
      rw [ha_eq, Nat.zero_mul] at hc
      omega
    have h_mul := Nat.mul_lt_mul_of_pos_left h_gt h_a_pos
    have h_bound := Nat.mul_le_mul_right q3 h_step6
    have h_contra : (m+m)/(2*p1) * (2*p1) < (m+m)/q3 * q3 := Nat.lt_of_lt_of_le h_mul h_bound
    rw [Nat.div_mul_cancel step13_div, Nat.div_mul_cancel hq3_div] at h_contra
    omega
  exact h_step7

lemma imo_2025_p4_5_3_5 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (q1 q2 q3 : ℕ)
  (hq1_gt1 : (1 : ℕ) < q1)
  (hq1_lt_q2 : q1 < q2)
  (hq2_lt_q3 : q2 < q3)
  (hq1_div : q1 ∣ m + m)
  (hq2_div : q2 ∣ m + m)
  (hq3_div : q3 ∣ m + m)
  (hf_eq : f (m + m) = (m + m) / q1 + (m + m) / q2 + (m + m) / q3)
  (h_no_div_between : ∀ (d : ℕ), d ∣ m + m → (2 : ℕ) < d → d < p1 → False)
  (hq1 : q1 = (2 : ℕ))
  (hq2 : q2 = p1)
  (hq3_ge_p1 : p1 < q3)
  (k : ℕ)
  (hk : q3 = k + k)
  (hk_gt_1 : (1 : ℕ) < k)
  (hk_div_m : k ∣ m)
  (hk_ge_mmin : m.minFac ≤ k)
  (hk_ge_p1 : p1 ≤ k) :
  q3 = (2 : ℕ) * p1 := by
  have step1_eq : q3 = 2 * k := by omega
  have step2_ineq : p1 ≤ k := hk_ge_p1
  have step3_ineq : 2 * p1 ≤ 2 * k := by omega
  have step4_ineq : 2 * p1 ≤ q3 := by omega
  have step5_eq : m + m = 2 * m := h_2m
  have step13_div : 2 * p1 ∣ m + m := by
    rw [step5_eq]
    exact Nat.mul_dvd_mul_left 2 h_p1_div
  have step14_gt : p1 < 2 * p1 := by omega
  have step_final : q3 ≤ 2 * p1 := by
    exact imo_2025_p4_5_3_5_0 f h_f step1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1
      p1 h_p1 h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5 h_2m q1 q2 q3 hq1_gt1 hq1_lt_q2
        hq2_lt_q3 hq1_div hq2_div hq3_div hf_eq h_no_div_between hq1 hq2 hq3_ge_p1 k hk hk_gt_1
          hk_div_m hk_ge_mmin hk_ge_p1 step1_eq step2_ineq step3_ineq step4_ineq step5_eq
            step13_div step14_gt
  exact le_antisymm step_final step4_ineq

lemma imo_2025_p4_5_3_1 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (q1 q2 q3 : ℕ)
  (hq1_gt1 : (1 : ℕ) < q1)
  (hq1_lt_q2 : q1 < q2)
  (hq2_lt_q3 : q2 < q3)
  (hq1_div : q1 ∣ m + m)
  (hq2_div : q2 ∣ m + m)
  (hq3_div : q3 ∣ m + m)
  (hf_eq : f (m + m) = (m + m) / q1 + (m + m) / q2 + (m + m) / q3)
  (h_no_div_between : ∀ (d : ℕ), d ∣ m + m → (2 : ℕ) < d → d < p1 → False) :
  q1 = (2 : ℕ) := by
  by_contra h_ne
  have h_q1_gt_2 : 2 < q1 := by omega
  have h_q1_ge_p1 : p1 ≤ q1 := by
    by_contra h_lt
    have h_q1_lt_p1 : q1 < p1 := by omega
    exact h_no_div_between q1 hq1_div h_q1_gt_2 h_q1_lt_p1
  have h_q1_ge_5 : 5 ≤ q1 := by omega
  have h_q2_ne_6 : q2 ≠ 6 := by
    intro h_eq
    have h6 : 6 ∣ m + m := h_eq ▸ hq2_div
    have h36 : 3 ∣ 6 := ⟨2, rfl⟩
    exact h_not3_mid (dvd_trans h36 h6)
  have h_q2_ge_7 : 7 ≤ q2 := by omega
  have h_q3_ne_8 : q3 ≠ 8 := by
    intro h_eq
    have h8 : 8 ∣ m + m := h_eq ▸ hq3_div
    have h48 : 4 ∣ 8 := ⟨2, rfl⟩
    exact h_not4_mid (dvd_trans h48 h8)
  have h_q3_ne_9 : q3 ≠ 9 := by
    intro h_eq
    have h9 : 9 ∣ m + m := h_eq ▸ hq3_div
    have h39 : 3 ∣ 9 := ⟨3, rfl⟩
    exact h_not3_mid (dvd_trans h39 h9)
  have h_q3_ge_10 : 10 ≤ q3 := by omega
  have h_d1 : 5 * ((m + m) / q1) ≤ m + m := by
    calc 5 * ((m + m) / q1) ≤ q1 * ((m + m) / q1) := Nat.mul_le_mul_right _ h_q1_ge_5
    _ ≤ m + m := Nat.mul_div_le _ _
  have h_d2 : 7 * ((m + m) / q2) ≤ m + m := by
    calc 7 * ((m + m) / q2) ≤ q2 * ((m + m) / q2) := Nat.mul_le_mul_right _ h_q2_ge_7
    _ ≤ m + m := Nat.mul_div_le _ _
  have h_d3 : 10 * ((m + m) / q3) ≤ m + m := by
    calc 10 * ((m + m) / q3) ≤ q3 * ((m + m) / q3) := Nat.mul_le_mul_right _ h_q3_ge_10
    _ ≤ m + m := Nat.mul_div_le _ _
  have h_sum_mul : 70 * ((m + m) / q1 + (m + m) / q2 + (m + m) / q3) ≤ 62 * m := by
    have h1 : 14 * (5 * ((m + m) / q1)) ≤ 14 * (m + m) := Nat.mul_le_mul_left 14 h_d1
    have h2 : 10 * (7 * ((m + m) / q2)) ≤ 10 * (m + m) := Nat.mul_le_mul_left 10 h_d2
    have h3 : 7 * (10 * ((m + m) / q3)) ≤ 7 * (m + m) := Nat.mul_le_mul_left 7 h_d3
    omega
  have h_sum_lt : (m + m) / q1 + (m + m) / q2 + (m + m) / q3 < m := by
    have m_pos : 0 < m := by omega
    omega
  let L := (m + m).properDivisors.sort (fun x1 x2 => x1 ≥ x2)
  have hd_max : ∀ (L' : List ℕ) (x : ℕ), x ∈ L' → List.Pairwise (fun x1 x2 => x1 ≥ x2) L' → x ≤ L'[(0:ℕ)]! := by
    intro L' x h_in h_sort
    cases L' with
    | nil => contradiction
    | cons a l =>
      have h_0 : (a :: l)[(0:ℕ)]! = a := rfl
      rw [h_0]
      rw [List.pairwise_cons] at h_sort
      have h_mem : x = a ∨ x ∈ l := List.mem_cons.mp h_in
      cases h_mem with
      | inl h_eq => omega
      | inr h_in_l => exact h_sort.1 x h_in_l
  have h_m_prop : m ∈ (m + m).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨2, by omega⟩, by omega⟩
  have h_m_in_L : m ∈ L := (Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mpr h_m_prop
  have h_L_sorted : List.Pairwise (fun x1 x2 => x1 ≥ x2) L := Finset.sort_sorted _ _
  have h_L0_ge : m ≤ L[(0:ℕ)]! := hd_max L m h_m_in_L h_L_sorted
  have h_f_val : f (m + m) = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := by
    calc
      f (m + m) = ((m + m).properDivisors.sort fun x1 x2 => x1 ≥ x2)[(0 : ℕ)]! +
                  ((m + m).properDivisors.sort fun x1 x2 => x1 ≥ x2)[(1 : ℕ)]! +
                  ((m + m).properDivisors.sort fun x1 x2 => x1 ≥ x2)[(2 : ℕ)]! := by rw [h_f]
      _ = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := rfl
  have h_f_ge : m ≤ f (m + m) := by
    rw [h_f_val]
    omega
  have h_f_eq_sum : f (m + m) = (m + m) / q1 + (m + m) / q2 + (m + m) / q3 := hf_eq
  have h_contradiction : False := by
    rw [h_f_eq_sum] at h_f_ge
    omega
  exact h_contradiction

lemma imo_2025_p4_5_3_4 (m : ℕ) (h_2m : m + m = (2 : ℕ) * m) (q3 : ℕ) (hq3_div : q3 ∣ m + m) (k : ℕ) (hk : q3 = k + k) :
  (2 : ℕ) * k ∣ (2 : ℕ) * m := by
  rw [hk] at hq3_div
  rw [h_2m] at hq3_div
  have h_k : k + k = (2 : ℕ) * k := by omega
  rw [h_k] at hq3_div
  exact hq3_div

lemma imo_2025_p4_5_3_6 (m : ℕ) (h_m_odd : Odd m) (h_not3_m : ¬(3 : ℕ) ∣ m) (h_m_gt_1 : (1 : ℕ) < m) (p1 : ℕ) (h_p1 : p1 = m.minFac) (h_m_ne_one : m ≠ (1 : ℕ)) (h_p1_prime : Nat.Prime p1) (h_p1_div : p1 ∣ m) (h_p1_odd : Odd p1) (h_p1_ge_5 : (5 : ℕ) ≤ p1) (hp1_le_m : p1 ≤ m) :
  (3 : ℕ) * (m / p1) < m + m := by
  let k : ℕ := m / p1
  have h_zero_lt_m : 0 < m := Nat.lt_trans Nat.zero_lt_one h_m_gt_1
  have h_div_exact : p1 * (m / p1) = m := Nat.mul_div_cancel' h_p1_div
  have h_p1_k_eq_m : p1 * k = m := h_div_exact
  have hk_gt_zero : 0 < k := by
    by_cases hk : k = 0
    .
      have m_eq_zero : m = 0 := by
        calc m = p1 * k := h_p1_k_eq_m.symm
             _ = p1 * 0 := by rw [hk]
             _ = 0 := Nat.mul_zero p1
      have h_zero_lt_zero : 0 < 0 := by
        calc 0 < m := h_zero_lt_m
             _ = 0 := m_eq_zero
      exact False.elim (lt_irrefl (0 : ℕ) h_zero_lt_zero)
    .
      exact Nat.pos_of_ne_zero hk
  have h_3_lt_10 : (3 : ℕ) < 10 := by decide
  have h_3k_lt_10k : 3 * k < 10 * k := Nat.mul_lt_mul_of_pos_right h_3_lt_10 hk_gt_zero
  have h_5_le_p1 : 5 ≤ p1 := h_p1_ge_5
  have h_2_5_le_2_p1 : 2 * 5 ≤ 2 * p1 := Nat.mul_le_mul_left 2 h_5_le_p1
  have h_10_le_2p1 : 10 ≤ 2 * p1 := h_2_5_le_2_p1
  have h_10k_le_2p1k : 10 * k ≤ (2 * p1) * k := Nat.mul_le_mul_right k h_10_le_2p1
  have h_3k_lt_2p1_k : 3 * k < (2 * p1) * k := lt_of_lt_of_le h_3k_lt_10k h_10k_le_2p1k
  have h_assoc : (2 * p1) * k = 2 * (p1 * k) := by rw [mul_assoc]
  have h_2p1_k_eq_2m : (2 * p1) * k = 2 * m := by
    calc (2 * p1) * k = 2 * (p1 * k) := h_assoc
         _ = 2 * m := by rw [h_p1_k_eq_m]
  have h_2m_eq_m_add_m : 2 * m = m + m := by omega
  have h_3k_lt_m_m : 3 * k < m + m := by
    calc 3 * k < (2 * p1) * k := h_3k_lt_2p1_k
         _ = 2 * m := h_2p1_k_eq_2m
         _ = m + m := h_2m_eq_m_add_m
  exact h_3k_lt_m_m

lemma imo_2025_p4_5_3_3 (m p1 q3 : ℕ)
  (h_sum : (2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3) = (2 : ℕ) * (m / p1 + m / q3)) :
  Even ((2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3)) := by
  have step4_1 : m / p1 ∈ (Set.univ : Set ℕ) := Set.mem_univ (m / p1)
  have step4_2 : m / q3 ∈ (Set.univ : Set ℕ) := Set.mem_univ (m / q3)
  have step5 : m / p1 + m / q3 ∈ (Set.univ : Set ℕ) := Set.mem_univ (m / p1 + m / q3)
  let k : ℕ := m / p1 + m / q3
  have step7 : (2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3) = (2 : ℕ) * k := h_sum
  have step8 : ∀ x : ℕ, (∃ c : ℕ, x = (2 : ℕ) * c) → Even x := by
    intro x hx
    apply Exists.elim hx
    intro c hc
    rw [hc]
    exact even_two_mul c
  let n : ℕ := (2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3)
  have step9_eq : n = (2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3) := rfl
  have step10 : n = (2 : ℕ) * k := Eq.trans step9_eq step7
  have step11 : ∃ c : ℕ, n = (2 : ℕ) * c := Exists.intro k step10
  have step12 : Even n := step8 n step11
  have step13 : Even ((2 : ℕ) * (m / p1) + (2 : ℕ) * (m / q3)) := step12
  exact step13

lemma imo_2025_p4_5_3_2_0 (L : List ℕ) (h_L_len : (3 : ℕ) ≤ L.length) :
  ∃ (x : ℕ) (y : ℕ) (z : ℕ) (tail : List ℕ), L = x :: y :: z :: tail := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
  ·
    simp at h_L_len
  ·
    simp at h_L_len
  ·
    simp at h_L_len
  ·
    exact ⟨x, y, z, tail, rfl⟩

lemma imo_2025_p4_5_3_2 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1)
  (h_2m : m + m = (2 : ℕ) * m)
  (q1 q2 q3 : ℕ)
  (hq1_gt1 : (1 : ℕ) < q1)
  (hq1_lt_q2 : q1 < q2)
  (hq2_lt_q3 : q2 < q3)
  (hq1_div : q1 ∣ m + m)
  (hq2_div : q2 ∣ m + m)
  (hq3_div : q3 ∣ m + m)
  (hf_eq : f (m + m) = (m + m) / q1 + (m + m) / q2 + (m + m) / q3)
  (h_no_div_between : ∀ (d : ℕ), d ∣ m + m → (2 : ℕ) < d → d < p1 → False)
  (hq1 : q1 = (2 : ℕ)) :
  q2 = p1 := by
  have h_m_pos : 0 < m := by omega
  have h2m_pos : 0 < m + m := by omega
  have h_div_lt_div : ∀ a b, a ∣ m + m → b ∣ m + m → a < b → (m + m) / b < (m + m) / a := by
    intro a b ha hb hab
    by_contra! h_le
    have H1 : a * ((m + m) / a) = m + m := Nat.mul_div_cancel' ha
    have H2 : b * ((m + m) / b) = m + m := Nat.mul_div_cancel' hb
    have h_pos_a : 0 < (m + m) / a := by
      rcases Nat.eq_zero_or_pos ((m + m) / a) with h | h
      .
        rw [h, mul_zero] at H1; omega
      .
        exact h
    have h_pos_b : 0 < (m + m) / b := by
      rcases Nat.eq_zero_or_pos ((m + m) / b) with h | h
      .
        rw [h, mul_zero] at H2; omega
      .
        exact h
    have H3 : a * ((m + m) / a) ≤ a * ((m + m) / b) := Nat.mul_le_mul_left a h_le
    have H4 : a * ((m + m) / b) < b * ((m + m) / b) := Nat.mul_lt_mul_of_pos_right hab h_pos_b
    have H5 : a * ((m + m) / a) < b * ((m + m) / b) := lt_of_le_of_lt H3 H4
    rw [H1, H2] at H5
    omega
  have h_in_proper : ∀ a, a ∣ m + m → 1 < a → (m + m) / a ∈ (m + m).properDivisors := by
    intro a ha_dvd ha_gt1
    have hdvd : (m + m) / a ∣ m + m := by
      use a
      rw [mul_comm]
      exact (Nat.mul_div_cancel' ha_dvd).symm
    rw [Nat.mem_properDivisors]
    refine ⟨hdvd, ?_⟩
    have H1 : a * ((m + m) / a) = m + m := Nat.mul_div_cancel' ha_dvd
    have h_pos_div : 0 < (m + m) / a := by
      rcases Nat.eq_zero_or_pos ((m + m) / a) with h | h
      .
        rw [h, mul_zero] at H1; omega
      .
        exact h
    calc (m + m) / a = 1 * ((m + m) / a) := (one_mul _).symm
         _ < a * ((m + m) / a) := Nat.mul_lt_mul_of_pos_right ha_gt1 h_pos_div
         _ = m + m := H1
  have h_x_eq : m + m = 2 * m := h_2m
  have h_p1_dvd_m : p1 ∣ m := h_p1_div
  have h_p1_dvd_2m : p1 ∣ m + m := dvd_add h_p1_div h_p1_div
  have h_q1_eq_2 : q1 = 2 := hq1
  have h_2_lt_q2 : 2 < q2 := by rw [← h_q1_eq_2]; exact hq1_lt_q2
  have h_q2_dvd : q2 ∣ m + m := hq2_div
  have h_q2_ge_p1 : p1 ≤ q2 := by
    by_contra! h_q2_lt_p1
    exact h_no_div_between q2 h_q2_dvd h_2_lt_q2 h_q2_lt_p1
  have h_q2_le_p1 : q2 ≤ p1 := by
    by_contra! h_p1_lt_q2
    have h_p1_lt_q3 : p1 < q3 := calc p1 < q2 := h_p1_lt_q2
                                     _ < q3 := hq2_lt_q3
    have h2_dvd : 2 ∣ m + m := ⟨m, h_x_eq⟩
    have h2_lt_p1 : 2 < p1 := by omega
    have hd1_lt_d2 : (m + m) / q3 < (m + m) / p1 := h_div_lt_div p1 q3 h_p1_dvd_2m hq3_div h_p1_lt_q3
    have hd2_lt_d3 : (m + m) / p1 < (m + m) / 2 := h_div_lt_div 2 p1 h2_dvd h_p1_dvd_2m h2_lt_p1
    have hq3_gt1 : 1 < q3 := by omega
    have hd1_in_S : (m + m) / q3 ∈ (m + m).properDivisors := h_in_proper q3 hq3_div hq3_gt1
    have hd2_in_S : (m + m) / p1 ∈ (m + m).properDivisors := h_in_proper p1 h_p1_dvd_2m (by omega)
    have hd3_in_S : (m + m) / 2 ∈ (m + m).properDivisors := h_in_proper 2 h2_dvd (by omega)
    let S := (m + m).properDivisors
    let L := S.sort (fun x1 x2 : ℕ => x1 ≥ x2)
    have h_L_len : 3 ≤ L.length := by
      change 3 ≤ (S.sort _).length
      rw [Finset.length_sort]
      exact h_card
    have h_ex : ∃ (x y z : ℕ) (tail : List ℕ), L = x :: y :: z :: tail := by
      exact imo_2025_p4_3_0 (m + m) h_L_len
    obtain ⟨x, y, z, tail, hL_eq⟩ := h_ex
    have h_f_val : f (m + m) = x + y + z := by
      have H : f (m + m) = (((m + m).properDivisors.sort (fun x1 x2 : ℕ => x1 ≥ x2))[(0 : ℕ)]! +
          ((m + m).properDivisors.sort (fun x1 x2 : ℕ => x1 ≥ x2))[(1 : ℕ)]! +
        ((m + m).properDivisors.sort (fun x1 x2 : ℕ => x1 ≥ x2))[(2 : ℕ)]!) := congrFun h_f (m + m)
      have H' : f (m + m) = L[(0 : ℕ)]! + L[(1 : ℕ)]! + L[(2 : ℕ)]! := H
      rw [hL_eq] at H'
      exact H'
    have hdps : List.Pairwise (fun x1 x2 : ℕ => x1 ≥ x2) (x :: y :: z :: tail) := by
      rw [← hL_eq]
      apply Finset.pairwise_sort
    have ⟨h_x_ge_all, hdps2⟩ := List.pairwise_cons.mp hdps
    have ⟨h_y_ge_all, hdps3⟩ := List.pairwise_cons.mp hdps2
    have ⟨h_z_ge_all, _⟩ := List.pairwise_cons.mp hdps3
    have hd3_in_L : (m + m) / 2 ∈ L := by
      change (m + m) / 2 ∈ S.sort _
      rw [Finset.mem_sort]
      exact hd3_in_S
    have hd2_in_L : (m + m) / p1 ∈ L := by
      change (m + m) / p1 ∈ S.sort _
      rw [Finset.mem_sort]
      exact hd2_in_S
    have hd1_in_L : (m + m) / q3 ∈ L := by
      change (m + m) / q3 ∈ S.sort _
      rw [Finset.mem_sort]
      exact hd1_in_S
    have hd3_le_x : (m + m) / 2 ≤ x := by
      have hin : (m + m) / 2 ∈ x :: y :: z :: tail := by rw [← hL_eq]; exact hd3_in_L
      cases List.mem_cons.mp hin with
      | inl h_eq => exact le_of_eq h_eq
      | inr h_tail => exact h_x_ge_all _ h_tail
    have hd2_le_y : (m + m) / p1 ≤ y := by
      have hin : (m + m) / p1 ∈ x :: y :: z :: tail := by rw [← hL_eq]; exact hd2_in_L
      cases List.mem_cons.mp hin with
      | inl h_eq =>
        exfalso
        have H1 : x = (m + m) / p1 := h_eq.symm
        omega
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h2 => exact le_of_eq h2
        | inr h2 => exact h_y_ge_all _ h2
    have hd1_le_z : (m + m) / q3 ≤ z := by
      have hin : (m + m) / q3 ∈ x :: y :: z :: tail := by rw [← hL_eq]; exact hd1_in_L
      cases List.mem_cons.mp hin with
      | inl h_eq =>
        exfalso
        have H1 : x = (m + m) / q3 := h_eq.symm
        omega
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h2 =>
          exfalso
          have H1 : y = (m + m) / q3 := h2.symm
          omega
        | inr h2 =>
          cases List.mem_cons.mp h2 with
          | inl h3 => exact le_of_eq h3
          | inr h3 => exact h_z_ge_all _ h3
    have h_sum_le : (m + m) / q3 + (m + m) / p1 + (m + m) / 2 ≤ x + y + z := by omega
    have h_sum_eq : x + y + z = (m + m) / 2 + (m + m) / q2 + (m + m) / q3 := by
      calc x + y + z = f (m + m) := h_f_val.symm
           _ = (m + m) / q1 + (m + m) / q2 + (m + m) / q3 := hf_eq
           _ = (m + m) / 2 + (m + m) / q2 + (m + m) / q3 := by rw [hq1]
    have h_contra_div : (m + m) / q2 < (m + m) / p1 := h_div_lt_div p1 q2 h_p1_dvd_2m hq2_div h_p1_lt_q2
    have H_final : (m + m) / q3 + (m + m) / p1 + (m + m) / 2 ≤ (m + m) / 2 + (m + m) / q2 + (m + m) / q3 := by
      rw [← h_sum_eq]
      exact h_sum_le
    omega
  exact le_antisymm h_q2_le_p1 h_q2_ge_p1

lemma imo_2025_p4_5_3_0 (m : ℕ) (h_2m : m + m = (2 : ℕ) * m) (d : ℕ) (hd : d ∣ m + m) (k : ℕ) (hk : d = k + k) :
  (2 : ℕ) * k ∣ (2 : ℕ) * m := by
  rw [hk] at hd
  have h_k : k + k = (2 : ℕ) * k := by omega
  rw [h_k] at hd
  rw [h_2m] at hd
  exact hd

lemma imo_2025_p4_5_3 (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3)
  (m : ℕ)
  (h_not4_mid : ¬(4 : ℕ) ∣ m + m)
  (h_not3_mid : ¬(3 : ℕ) ∣ m + m)
  (h_card : (3 : ℕ) ≤ (m + m).properDivisors.card)
  (h_m_odd : Odd m)
  (h_not3_m : ¬(3 : ℕ) ∣ m)
  (h_m_gt_1 : (1 : ℕ) < m)
  (p1 : ℕ)
  (h_p1 : p1 = m.minFac)
  (h_m_ne_one : m ≠ (1 : ℕ))
  (h_p1_prime : Nat.Prime p1)
  (h_p1_div : p1 ∣ m)
  (h_p1_odd : Odd p1)
  (h_p1_ge_5 : (5 : ℕ) ≤ p1) :
  Odd (f (m + m)) ∨ f (m + m) < m + m ∧ ¬(3 : ℕ) ∣ f (m + m) := by
  have h_2m : m + m = 2 * m := by omega
  obtain ⟨q1, q2, q3, hq1_gt1, hq1_lt_q2, hq2_lt_q3, hq1_div, hq2_div, hq3_div, hf_eq⟩ := step1 (m + m) h_card
  have h_no_div_between : ∀ d, d ∣ (m + m) → 2 < d → d < p1 → False := by
    intro d hd hd_gt2 hd_lt_p1
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | h_odd
    .
      have hd2 : 2 * k ∣ 2 * m := by exact imo_2025_p4_5_3_4 m h_2m d hd k hk
      have hk_div : k ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 2 > 0) hd2
      have hk_ge : p1 ≤ k := by
        rw [h_p1]
        exact Nat.minFac_le_of_dvd (by omega) hk_div
      omega
    .
      have h_coprime : Nat.Coprime 2 d := Nat.coprime_two_left.mpr h_odd
      have hd_div_m : d ∣ m := by
        have hd2 : d ∣ 2 * m := by rwa [h_2m] at hd
        exact h_coprime.symm.dvd_of_dvd_mul_left hd2
      have hd_ge : p1 ≤ d := by
        rw [h_p1]
        exact Nat.minFac_le_of_dvd (by omega) hd_div_m
      omega
  have hq1 : q1 = 2 := by
    apply imo_2025_p4_5_3_1 f h_f step1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1 p1
      h_p1 h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5 h_2m q1 q2 q3 hq1_gt1 hq1_lt_q2
        hq2_lt_q3 hq1_div hq2_div hq3_div hf_eq h_no_div_between
  have hq2 : q2 = p1 := by
    apply imo_2025_p4_5_3_2 f h_f step1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1 p1
      h_p1 h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5 h_2m q1 q2 q3 hq1_gt1 hq1_lt_q2
        hq2_lt_q3 hq1_div hq2_div hq3_div hf_eq h_no_div_between hq1
  have hq3_ge_p1 : p1 < q3 := by omega
  have h_cases_q3 : Even q3 ∨ Odd q3 := Nat.even_or_odd q3
  cases h_cases_q3 with
  | inr hq3_odd =>
    left
    have hq3_div_m : q3 ∣ m := by
      have hdvd : q3 ∣ 2 * m := by rwa [h_2m] at hq3_div
      have h_coprime : Nat.Coprime 2 q3 := Nat.coprime_two_left.mpr hq3_odd
      exact h_coprime.symm.dvd_of_dvd_mul_left hdvd
    have h_eval : f (m + m) = m + 2 * (m / p1) + 2 * (m / q3) := by
      rw [hf_eq, hq1, hq2, h_2m]
      rw [Nat.mul_div_cancel_left m (by decide)]
      rw [Nat.mul_div_assoc _ h_p1_div, Nat.mul_div_assoc _ hq3_div_m]
    have h_odd_total : Odd (m + (2 * (m / p1) + 2 * (m / q3))) := by
      have h_sum : 2 * (m / p1) + 2 * (m / q3) = 2 * (m / p1 + m / q3) := (Nat.mul_add 2 (m / p1) (m / q3)).symm
      have h_even : Even (2 * (m / p1) + 2 * (m / q3)) := by exact imo_2025_p4_5_3_3 m p1 q3 h_sum
      exact Odd.add_even h_m_odd h_even
    have h_eval_p : f (m + m) = m + (2 * (m / p1) + 2 * (m / q3)) := by omega
    rw [h_eval_p]
    exact h_odd_total
  | inl hq3_even =>
    right
    obtain ⟨k, hk⟩ := hq3_even
    have hk_gt_1 : 1 < k := by omega
    have hk_div_m : k ∣ m := by
      have hd2 : 2 * k ∣ 2 * m := by exact imo_2025_p4_5_3_4 m h_2m q3 hq3_div k hk
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 2 > 0) hd2
    have hk_ge_mmin : m.minFac ≤ k := Nat.minFac_le_of_dvd hk_gt_1 hk_div_m
    have hk_ge_p1 : p1 ≤ k := by rwa [← h_p1] at hk_ge_mmin
    have hq3_eq : q3 = 2 * p1 := by
      apply imo_2025_p4_5_3_5 f h_f step1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1
        p1 h_p1 h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5 h_2m q1 q2 q3 hq1_gt1 hq1_lt_q2
          hq2_lt_q3 hq1_div hq2_div hq3_div hf_eq h_no_div_between hq1 hq2 hq3_ge_p1 k hk hk_gt_1
            hk_div_m hk_ge_mmin hk_ge_p1
    have h_eval : f (m + m) = m + 3 * (m / p1) := by
       rw [hf_eq, hq1, hq2, hq3_eq, h_2m]
       rw [Nat.mul_div_cancel_left m (by decide)]
       rw [Nat.mul_div_assoc _ h_p1_div]
       have h_c3 : (2 * m) / (2 * p1) = m / p1 := Nat.mul_div_mul_left m p1 (by decide)
       rw [h_c3]
       omega
    have hp1_le_m : p1 ≤ m := Nat.le_of_dvd (by omega) h_p1_div
    have h_bound : 3 * (m / p1) < m + m := by
      exact
        imo_2025_p4_5_3_6 m h_m_odd h_not3_m h_m_gt_1 p1 h_p1 h_m_ne_one h_p1_prime h_p1_div
          h_p1_odd h_p1_ge_5 hp1_le_m
    have h_goal_bound : f (m + m) < m + m := by
      apply imo_2025_p4_5_3_7 f h_f m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1
        p1 h_p1 h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5 h_2m h_eval hp1_le_m h_bound
    have h_eval_fac : f (m + m) = (m / p1) * (p1 + 3) := by
      exact imo_2025_p4_5_3_8 f m p1 h_p1_div h_eval
    have h_not_3_div : ¬(3 : ℕ) ∣ f (m + m) := by
       rw [h_eval_fac]
       intro h_cont
       have h_prime_3 : Nat.Prime 3 := Nat.prime_three
       cases (Nat.Prime.dvd_mul h_prime_3).mp h_cont with
       | inl h3_mp1 =>
         have h3_m : 3 ∣ m := dvd_trans h3_mp1 (Nat.div_dvd_of_dvd h_p1_div)
         exact h_not3_m h3_m
       | inr h3_p13 =>
         have h3_p1 : 3 ∣ p1 := by exact imo_2025_p4_5_3_9 p1 h3_p13
         have h_3_eq_p1 : 3 = p1 := Nat.Prime.eq_one_or_self_of_dvd h_p1_prime _ h3_p1 |>.resolve_left (by decide)
         omega
    exact ⟨h_goal_bound, h_not_3_div⟩

lemma imo_2025_p4_5_2 (m : ℕ) (h_m_odd : Odd m) (h_m_gt_1 : (1 : ℕ) < m) (p1 : ℕ)
    (h_p1 : p1 = m.minFac) (h_m_ne_one : m ≠ (1 : ℕ))
    (h_p1_prime : Nat.Prime p1) (h_p1_div : p1 ∣ m) :
  Odd p1 := by
  have h_step2 : ∃ k : ℕ, m = p1 * k := h_p1_div
  rcases h_step2 with ⟨k, hk⟩
  have h_step3 : Odd (p1 * k) := by
    have h_m_odd_copy := h_m_odd
    rw [hk] at h_m_odd_copy
    exact h_m_odd_copy
  have h_step4 : ∀ x y : ℕ, Odd (x * y) ↔ Odd x ∧ Odd y := by
    intros x y
    exact odd_mul
  have h_step5 : Odd (p1 * k) ↔ Odd p1 ∧ Odd k := h_step4 p1 k
  have h_step6 : Odd p1 ∧ Odd k := h_step5.mp h_step3
  have h_step7 : Odd p1 := h_step6.left
  exact h_step7

lemma imo_2025_p4_5_0 (m : ℕ) (h_not4_mid : ¬(4 : ℕ) ∣ m + m) :
  Odd m := by
  by_contra h_not_odd
  have hm_mod : m % 2 = 0 := by
    by_contra h_mod
    have h_mod_one : m % 2 = 1 := by omega
    have h_is_odd : Odd m := ⟨m / 2, by omega⟩
    exact h_not_odd h_is_odd
  have h_even_k : ∃ k : ℕ, m = 2 * k := by
    use (m / 2)
    omega
  rcases h_even_k with ⟨k, hk⟩
  have h_subst : m + m = 4 * k := by
    calc
      m + m = 2 * k + 2 * k := by rw [hk]
      _ = 4 * k := by omega
  have h_div : (4 : ℕ) ∣ m + m := by
    rw [h_subst]
    exact ⟨k, by omega⟩
  exact h_not4_mid h_div

lemma imo_2025_p4_5 (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 : ∀ (x : ℕ),
    (3 : ℕ) ≤ x.properDivisors.card →
      ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
        (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3) :
  ∀ (x : ℕ),
    Even x → ¬(4 : ℕ) ∣ x → ¬(3 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∨ f x < x ∧ ¬(3 : ℕ) ∣ f x := by
  intro x h_even h_not4_mid h_not3_mid h_card
  obtain ⟨m, rfl⟩ := h_even
  have h_m_odd : Odd m := by exact imo_2025_p4_5_0 m h_not4_mid
  have h_not3_m : ¬(3 : ℕ) ∣ m := by
    rintro ⟨k, rfl⟩
    exact h_not3_mid ⟨2 * k, by ring⟩
  have h_m_gt_1 : 1 < m := by
    by_contra h_le
    have h_le1 : m < 2 := by omega
    interval_cases m
    .
      exact h_not4_mid ⟨0, by decide⟩
    .
      revert h_card; decide
  let p1 := m.minFac
  have h_m_ne_one : m ≠ 1 := by
    exact imo_2025_p4_5_1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1
  have h_p1_prime : p1.Prime := Nat.minFac_prime h_m_ne_one
  have h_p1_div : p1 ∣ m := Nat.minFac_dvd m
  have h_p1_odd : Odd p1 := by
    exact imo_2025_p4_5_2 m h_m_odd h_m_gt_1 p1 rfl h_m_ne_one h_p1_prime h_p1_div
  have h_p1_ge_5 : 5 ≤ p1 := by
    by_contra h_le
    have h_p1_lt_5 : p1 < 5 := by omega
    interval_cases p1
    .
      revert h_p1_prime; decide
    .
      revert h_p1_prime; decide
    .
      revert h_p1_odd; decide
    .
      exact h_not3_m h_p1_div
    .
      revert h_p1_prime; decide
  exact
    imo_2025_p4_5_3 f h_f step1 m h_not4_mid h_not3_mid h_card h_m_odd h_not3_m h_m_gt_1 m.minFac
      rfl h_m_ne_one h_p1_prime h_p1_div h_p1_odd h_p1_ge_5

lemma imo_2025_p4_4
  (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 : ∀ (x : ℕ),
    (3 : ℕ) ≤ x.properDivisors.card →
      ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
        (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3) :
  ∀ (x k : ℕ), x = (30 : ℕ) * k → Odd k → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∧ f x = (31 : ℕ) * k :=
by
  intro x k h1 h2 h3
  rcases h2 with ⟨m, hm⟩
  have hk : 1 ≤ k := by omega
  have hx_pos : x > 0 := by omega
  have h4_not_dvd : ¬ (4 ∣ x) := by
    rintro ⟨d, hd⟩
    omega
  have hd1 : 15 * k ∣ x := by
    use 2
    omega
  have hd2 : 10 * k ∣ x := by
    use 3
    omega
  have hd3 : 6 * k ∣ x := by
    use 5
    omega
  have hp1 : 15 * k < x := by omega
  have hp2 : 10 * k < x := by omega
  have hp3 : 6 * k < x := by omega
  have hdist1 : 15 * k > 10 * k := by omega
  have hdist2 : 10 * k > 6 * k := by omega
  have helper : ∀ (L : List ℕ) (a b c : ℕ),
      List.Pairwise (fun x1 x2 => x1 ≥ x2) L → a ∈ L → b ∈ L → c ∈ L → a > b → b > c →
      L[(0 : ℕ)]! + L[(1 : ℕ)]! + L[(2 : ℕ)]! ≥ a + b + c := by
    intro L a b c hs ha hb hc hab hbc
    have h0 : ∀ (l : List ℕ) (y : ℕ), y ∈ l → List.Pairwise (fun x1 x2 => x1 ≥ x2) l → l[(0 : ℕ)]! ≥ y := by
      intro l y hy hsl
      cases l with
      | nil => cases hy
      | cons hd tl =>
        have eq0 : (hd :: tl)[(0 : ℕ)]! = hd := rfl
        rw [eq0]
        cases List.mem_cons.mp hy with
        | inl h => omega
        | inr h =>
          have hsl_mp := List.pairwise_cons.mp hsl
          exact hsl_mp.1 y h
    cases L with
    | nil => cases ha
    | cons x0 L1 =>
      have hx0a : x0 ≥ a := h0 (x0 :: L1) a ha hs
      have hb_in_L1 : b ∈ L1 := by
        cases List.mem_cons.mp hb with
        | inl h => omega
        | inr h => exact h
      cases L1 with
      | nil => cases hb_in_L1
      | cons x1 L2 =>
        have hs1 : List.Pairwise (fun x1 x2 => x1 ≥ x2) (x1 :: L2) := (List.pairwise_cons.mp hs).2
        have hx1b : x1 ≥ b := h0 (x1 :: L2) b hb_in_L1 hs1
        have hc_in_L2 : c ∈ L2 := by
          have hc_in_L1 : c ∈ (x1 :: L2) := by
            cases List.mem_cons.mp hc with
            | inl h => omega
            | inr h => exact h
          cases List.mem_cons.mp hc_in_L1 with
          | inl h => omega
          | inr h => exact h
        cases L2 with
        | nil => cases hc_in_L2
        | cons x2 L3 =>
          have hs2 : List.Pairwise (fun x1 x2 => x1 ≥ x2) (x2 :: L3) := (List.pairwise_cons.mp hs1).2
          have hx2c : x2 ≥ c := h0 (x2 :: L3) c hc_in_L2 hs2
          change x0 + x1 + x2 ≥ a + b + c
          omega
  have hf_ge : f x ≥ 31 * k := by
    have h_fx : f x = (x.properDivisors.sort fun x1 x2 => x1 ≥ x2)[(0 : ℕ)]! +
      (x.properDivisors.sort fun x1 x2 => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun x1 x2 => x1 ≥ x2)[(2 : ℕ)]! := by rw [h_f]
    rw [h_fx]
    have hs : List.Pairwise (fun x1 x2 => x1 ≥ x2) (x.properDivisors.sort fun x1 x2 => x1 ≥ x2) := by apply Finset.pairwise_sort
    have h15 : 15 * k ∈ x.properDivisors.sort fun x1 x2 => x1 ≥ x2 := by
      simp only [Finset.mem_sort, Nat.mem_properDivisors]
      exact ⟨hd1, hp1⟩
    have h10 : 10 * k ∈ x.properDivisors.sort fun x1 x2 => x1 ≥ x2 := by
      simp only [Finset.mem_sort, Nat.mem_properDivisors]
      exact ⟨hd2, hp2⟩
    have h6 : 6 * k ∈ x.properDivisors.sort fun x1 x2 => x1 ≥ x2 := by
      simp only [Finset.mem_sort, Nat.mem_properDivisors]
      exact ⟨hd3, hp3⟩
    have H := helper (x.properDivisors.sort fun x1 x2 => x1 ≥ x2) (15 * k) (10 * k) (6 * k) hs h15 h10 h6 hdist1 hdist2
    omega
  obtain ⟨q1, q2, q3, hq1_gt, hq12, hq23, hq1_dvd, hq2_dvd, hq3_dvd, hf_eq⟩ := step1 x h3
  have hq1_ge : q1 ≥ 2 := by omega
  have hq2_ge : q2 ≥ 3 := by omega
  have hq3_ge : q3 ≥ 5 := by
    have hq3_neq_4 : q3 ≠ 4 := fun h => h4_not_dvd (h ▸ hq3_dvd)
    omega
  have hb1 : x / q1 ≤ 15 * k := by
    have h1_eq : q1 * (x / q1) = x := Nat.mul_div_cancel' hq1_dvd
    have h1_le := Nat.mul_le_mul_right (x / q1) hq1_ge
    omega
  have hb2 : x / q2 ≤ 10 * k := by
    have h2_eq : q2 * (x / q2) = x := Nat.mul_div_cancel' hq2_dvd
    have h2_le := Nat.mul_le_mul_right (x / q2) hq2_ge
    omega
  have hb3 : x / q3 ≤ 6 * k := by
    have h3_eq : q3 * (x / q3) = x := Nat.mul_div_cancel' hq3_dvd
    have h3_le := Nat.mul_le_mul_right (x / q3) hq3_ge
    omega
  have hf_le : f x ≤ 31 * k := by
    rw [hf_eq]
    omega
  have h_fx_eq : f x = 31 * k := by omega
  have h_fx_odd : Odd (f x) := by
    rw [h_fx_eq, hm]
    use 31 * m + 15
    omega
  exact ⟨h_fx_odd, h_fx_eq⟩

lemma imo_2025_p4_1
  (f : ℕ → ℕ)
  (h_f : f =
    fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3) :
  ∀ (x : ℕ), Odd x → (3 : ℕ) ≤ x.properDivisors.card → Odd (f x) ∧ (105 : ℕ) * f x ≤ (71 : ℕ) * x :=
by
  intro x h_odd h_card
  rcases step1 x h_card with ⟨q1, q2, q3, hq1_gt1, hq1_lt_q2, hq2_lt_q3, hq1_dvd, hq2_dvd, hq3_dvd, h_fx⟩
  have hq1_div_cancel : q1 * (x / q1) = x := by
    calc
      q1 * (x / q1) = (x / q1) * q1 := Nat.mul_comm _ _
      _ = x := Nat.div_mul_cancel hq1_dvd
  have hq2_div_cancel : q2 * (x / q2) = x := by
    calc
      q2 * (x / q2) = (x / q2) * q2 := Nat.mul_comm _ _
      _ = x := Nat.div_mul_cancel hq2_dvd
  have hq3_div_cancel : q3 * (x / q3) = x := by
    calc
      q3 * (x / q3) = (x / q3) * q3 := Nat.mul_comm _ _
      _ = x := Nat.div_mul_cancel hq3_dvd
  have H_odd_div : ∀ q : ℕ, q * (x / q) = x → Odd q ∧ Odd (x / q) := by
    intro q hq
    have hx_odd : Odd (q * (x / q)) := by
      rw [hq]
      exact h_odd
    exact Nat.odd_mul.mp hx_odd
  have hq1_odd_div : Odd (x / q1) := (H_odd_div q1 hq1_div_cancel).2
  have hq2_odd_div : Odd (x / q2) := (H_odd_div q2 hq2_div_cancel).2
  have hq3_odd_div : Odd (x / q3) := (H_odd_div q3 hq3_div_cancel).2
  have hq1_odd : Odd q1 := (H_odd_div q1 hq1_div_cancel).1
  have hq2_odd : Odd q2 := (H_odd_div q2 hq2_div_cancel).1
  have hq3_odd : Odd q3 := (H_odd_div q3 hq3_div_cancel).1
  rcases hq1_odd_div with ⟨kd1, hkd1⟩
  rcases hq2_odd_div with ⟨kd2, hkd2⟩
  rcases hq3_odd_div with ⟨kd3, hkd3⟩
  rcases hq1_odd with ⟨k1, hk1⟩
  rcases hq2_odd with ⟨k2, hk2⟩
  rcases hq3_odd with ⟨k3, hk3⟩
  have h_sum_odd : Odd (x / q1 + x / q2 + x / q3) := by
    use kd1 + kd2 + kd3 + 1
    omega
  have h_fx_odd : Odd (f x) := by
    rw [h_fx]
    exact h_sum_odd
  have hq1_ge_3 : q1 ≥ 3 := by omega
  have hq2_ge_5 : q2 ≥ 5 := by omega
  have hq3_ge_7 : q3 ≥ 7 := by omega
  have step9 : 3 * (x / q1) ≤ q1 * (x / q1) := Nat.mul_le_mul_right (x / q1) hq1_ge_3
  have step10 : 3 * (x / q1) ≤ x := by
    calc
      3 * (x / q1) ≤ q1 * (x / q1) := step9
      _ = x := hq1_div_cancel
  have step11 : 105 * (x / q1) ≤ 35 * x := by
    calc
      105 * (x / q1) = 35 * (3 * (x / q1)) := by omega
      _ ≤ 35 * x := Nat.mul_le_mul_left 35 step10
  have step12 : 5 * (x / q2) ≤ q2 * (x / q2) := Nat.mul_le_mul_right (x / q2) hq2_ge_5
  have step13 : 5 * (x / q2) ≤ x := by
    calc
      5 * (x / q2) ≤ q2 * (x / q2) := step12
      _ = x := hq2_div_cancel
  have step14 : 105 * (x / q2) ≤ 21 * x := by
    calc
      105 * (x / q2) = 21 * (5 * (x / q2)) := by omega
      _ ≤ 21 * x := Nat.mul_le_mul_left 21 step13
  have step15 : 7 * (x / q3) ≤ q3 * (x / q3) := Nat.mul_le_mul_right (x / q3) hq3_ge_7
  have step16 : 7 * (x / q3) ≤ x := by
    calc
      7 * (x / q3) ≤ q3 * (x / q3) := step15
      _ = x := hq3_div_cancel
  have step17 : 105 * (x / q3) ≤ 15 * x := by
    calc
      105 * (x / q3) = 15 * (7 * (x / q3)) := by omega
      _ ≤ 15 * x := Nat.mul_le_mul_left 15 step16
  have step18 : 105 * (x / q1) + 105 * (x / q2) + 105 * (x / q3) ≤ 35 * x + 21 * x + 15 * x := by
    omega
  have step21 : 105 * (x / q1 + x / q2 + x / q3) ≤ 71 * x := by
    calc
      105 * (x / q1 + x / q2 + x / q3) = 105 * (x / q1) + 105 * (x / q2) + 105 * (x / q3) := by omega
      _ ≤ 35 * x + 21 * x + 15 * x := step18
      _ = 71 * x := by omega
  have step22 : 105 * f x ≤ 71 * x := by
    calc
      105 * f x = 105 * (x / q1 + x / q2 + x / q3) := congrArg (fun u => 105 * u) h_fx
      _ ≤ 71 * x := step21
  exact ⟨h_fx_odd, step22⟩

lemma imo_2025_p4_2_2 (x q3 : ℕ) (hq3x : q3 ∣ x) (hd3 : (4 : ℕ) ≤ q3) :
  (4 : ℕ) * (x / q3) ≤ x := by
  obtain ⟨k, rfl⟩ := hq3x
  have hpos : 0 < q3 := by omega
  rw [Nat.mul_div_cancel_left k hpos]
  exact Nat.mul_le_mul_right k hd3

lemma imo_2025_p4_2_3_2
  (x k : ℕ)
  (hk : x = (12 : ℕ) * k)
  (R : ℕ → ℕ → Prop)
  (h_R : R = fun (x1 x2 : ℕ) => x1 ≥ x2)
  [IsTrans ℕ R]
  [IsAntisymm ℕ R]
  [IsTotal ℕ R]
  [DecidableRel R]
  (L : List ℕ)
  (h_L : L = x.properDivisors.sort R)
  (hk1 : k ≥ (1 : ℕ))
  (hd1_mem : (6 : ℕ) * k ∈ x.properDivisors)
  (hd2_mem : (4 : ℕ) * k ∈ x.properDivisors)
  (hd3_mem : (3 : ℕ) * k ∈ x.properDivisors)
  (a b c : ℕ)
  (t : List ℕ)
  (hL_eq : L = a :: b :: c :: t)
  (h_pw_abc : List.Pairwise R (a :: b :: c :: t))
  (h_pw_bc : List.Pairwise R (b :: c :: t))
  (h_pw_c : List.Pairwise R (c :: t))
  (h_a_ge : ∀ y ∈ b :: c :: t, a ≥ y)
  (h_b_ge : ∀ y ∈ c :: t, b ≥ y)
  (h_c_ge : ∀ y ∈ t, c ≥ y)
  (ha_6k : a ≥ (6 : ℕ) * k) :
  b ≥ (4 : ℕ) * k := by
  have h2 : ∀ y, y ∈ L ↔ y ∈ x.properDivisors := by
    intro y
    rw [h_L, Finset.mem_sort]
  have h3 : (4 : ℕ) * k ∈ L := by
    rw [h2 ((4 : ℕ) * k)]
    exact hd2_mem
  have h4 : (4 : ℕ) * k ∈ a :: b :: c :: t := by
    rw [←hL_eq]
    exact h3
  have h5 : (4 : ℕ) * k = a ∨ (4 : ℕ) * k = b ∨ (4 : ℕ) * k ∈ c :: t := by
    have h4_1 : (4 : ℕ) * k = a ∨ (4 : ℕ) * k ∈ b :: c :: t := List.mem_cons.mp h4
    rcases h4_1 with h4a | h4bc
    .
      left
      exact h4a
    .
      right
      have h4_2 : (4 : ℕ) * k = b ∨ (4 : ℕ) * k ∈ c :: t := List.mem_cons.mp h4bc
      rcases h4_2 with h4b | h4c
      .
        left
        exact h4b
      .
        right
        exact h4c
  have h15 : (4 : ℕ) * k ≠ a := by
    intro h6
    have h7 : (4 : ℕ) * k ≥ (6 : ℕ) * k := by
      rw [h6]
      exact ha_6k
    have h8a : (6 : ℕ) = 4 + 2 := rfl
    have h8 : (6 : ℕ) * k = (4 : ℕ) * k + (2 : ℕ) * k := by
      calc (6 : ℕ) * k = (4 + 2) * k := by rw [h8a]
        _ = (4 : ℕ) * k + (2 : ℕ) * k := Nat.add_mul 4 2 k
    have h9 : (4 : ℕ) * k ≥ (4 : ℕ) * k + (2 : ℕ) * k := by
      rw [h8] at h7
      exact h7
    have h10 : 0 ≥ (2 : ℕ) * k := by
      omega
    have h11 : (2 : ℕ) * 1 ≤ (2 : ℕ) * k := Nat.mul_le_mul_left 2 hk1
    have h12_eq : (2 : ℕ) * 1 = 2 := rfl
    have h12 : 2 ≤ (2 : ℕ) * k := by
      rw [←h12_eq]
      exact h11
    have h13 : (0 : ℕ) ≥ 2 := by
      exact Nat.le_trans h12 h10
    have h14 : False := by
      revert h13
      omega
    exact h14
  have h16 : (4 : ℕ) * k = b ∨ (4 : ℕ) * k ∈ c :: t := by
    rcases h5 with h5a | h5bc
    .
      exfalso
      exact h15 h5a
    .
      exact h5bc
  rcases h16 with h_case1 | h_case2
  ·
    have h18 : b ≥ (4 : ℕ) * k := by
      omega
    exact h18
  ·
    have h20 : ∀ y ∈ c :: t, b ≥ y := h_b_ge
    have h21 : b ≥ (4 : ℕ) * k := by
      exact h20 ((4 : ℕ) * k) h_case2
    exact h21

lemma imo_2025_p4_2_3_1
  (x k : ℕ)
  (L : List ℕ)
  (h_L : L = x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2))
  (hd1_mem : (6 : ℕ) * k ∈ x.properDivisors)
  (a b c : ℕ)
  (t : List ℕ)
  (hL_eq : L = a :: b :: c :: t)
  (h_pw_abc : List.Pairwise (fun (x1 x2 : ℕ) => x1 ≥ x2) (a :: b :: c :: t))
  (h_a_ge : ∀ y ∈ b :: c :: t, a ≥ y) :
  a ≥ (6 : ℕ) * k := by
  have h6 : (6 : ℕ) * k ∈ x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) := by
    rw [Finset.mem_sort]
    exact hd1_mem
  have h7 : (6 : ℕ) * k ∈ L := by
    rw [h_L]
    exact h6
  have h8 : (6 : ℕ) * k ∈ a :: b :: c :: t := by
    rw [← hL_eq]
    exact h7
  have h11 : (6 : ℕ) * k = a ∨ (6 : ℕ) * k ∈ b :: c :: t := by
    rw [← List.mem_cons]
    exact h8
  cases h11 with
  | inl hc1 =>
    have hc1_symm : a = (6 : ℕ) * k := hc1.symm
    have h14 : a ≥ (6 : ℕ) * k := by
      rw [hc1_symm]
    exact h14
  | inr hc2 =>
    have h16 : ∀ y ∈ b :: c :: t, a ≥ y := h_a_ge
    have h17 : (6 : ℕ) * k ∈ b :: c :: t → a ≥ (6 : ℕ) * k :=
      h16 ((6 : ℕ) * k)
    have h18 : a ≥ (6 : ℕ) * k :=
      h17 hc2
    exact h18

lemma imo_2025_p4_2_3_3
  (x k : ℕ)
  (hd3_mem : (3 : ℕ) * k ∈ x.properDivisors)
  (L : List ℕ)
  (h_L : L = x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)
  (a b c : ℕ)
  (t : List ℕ)
  (hL_eq : L = a :: b :: c :: t) :
  (3 : ℕ) * k ∈ a :: b :: c :: t := by
  have step4 : ((3 : ℕ) * k ∈ x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) ↔ (3 : ℕ) * k ∈ x.properDivisors := by
    rw [Finset.mem_sort]
  have step5 : (3 : ℕ) * k ∈ x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2 :=
    step4.mpr hd3_mem
  have step7 : (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) = L :=
    Eq.symm h_L
  have step8 : (3 : ℕ) * k ∈ L :=
    step7 ▸ step5
  have step10 : (3 : ℕ) * k ∈ a :: b :: c :: t :=
    hL_eq ▸ step8
  exact step10

lemma imo_2025_p4_2_3_0
  (x : ℕ)
  (R : ℕ → ℕ → Prop)
  (h_R : R = fun (x1 x2 : ℕ) => x1 ≥ x2)
  [DecidableRel R]
  [IsTrans ℕ R]
  [IsAntisymm ℕ R]
  [IsTotal ℕ R]
  (L : List ℕ)
  (h_L : L = x.properDivisors.sort R) :
  List.Pairwise R L := by
  have step1 : List.Pairwise R (x.properDivisors.sort R) := Finset.pairwise_sort x.properDivisors R
  have step2 : List.Pairwise R (x.properDivisors.sort R) := step1
  have step3 : L = x.properDivisors.sort R := h_L
  have step4 : x.properDivisors.sort R = L := step3.symm
  have step5 : List.Pairwise R L := step4 ▸ step2
  exact step5

lemma imo_2025_p4_2_3
  (f : ℕ → ℕ)
  (h_f :
    f = fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (x : ℕ)
  (h_card : (3 : ℕ) ≤ x.properDivisors.card)
  (k : ℕ)
  (hk : x = (12 : ℕ) * k) :
  (13 : ℕ) * x ≤ (12 : ℕ) * f x := by
  let R := fun (x1 x2 : ℕ) => x1 ≥ x2
  let L := x.properDivisors.sort R
  have hL_len : L.length = x.properDivisors.card := by
    calc L.length = (x.properDivisors.sort R).length := rfl
      _ = x.properDivisors.card := by simp only [Finset.length_sort]
  have hL_len' : L.length ≥ 3 := by omega
  have hk1 : k ≥ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    .
      have hx : x = 0 := by omega
      have h_card_zero : (0 : ℕ).properDivisors = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        rw [Nat.mem_properDivisors] at hy
        omega
      have h_card_val : (0 : ℕ).properDivisors.card = 0 := by
        rw [h_card_zero, Finset.card_empty]
      rw [hx] at h_card
      omega
    .
      exact hkpos
  have hd1_mem : 6 * k ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors, hk]
    exact ⟨⟨2, by ring⟩, by omega⟩
  have hd2_mem : 4 * k ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors, hk]
    exact ⟨⟨3, by ring⟩, by omega⟩
  have hd3_mem : 3 * k ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors, hk]
    exact ⟨⟨4, by ring⟩, by omega⟩
  obtain ⟨a, b, c, t, hL_eq⟩ : ∃ a b c t, L = a :: b :: c :: t := by
    cases eq1 : L with
    | nil =>
      rw [eq1] at hL_len'
      simp only [List.length_nil] at hL_len'
      omega
    | cons x1 L1 =>
      cases eq2 : L1 with
      | nil =>
        rw [eq1, eq2] at hL_len'
        simp only [List.length_nil, List.length_cons] at hL_len'
        omega
      | cons x2 L2 =>
        cases eq3 : L2 with
        | nil =>
          rw [eq1, eq2, eq3] at hL_len'
          simp only [List.length_nil, List.length_cons] at hL_len'
          omega
        | cons x3 L3 =>
          exact ⟨x1, x2, x3, L3, rfl⟩
  have h_pw_abc : List.Pairwise R (a :: b :: c :: t) := by
    have h_s : List.Pairwise R L := by exact imo_2025_p4_3_1 x
    rw [hL_eq] at h_s
    exact h_s
  have h_pw_bc : List.Pairwise R (b :: c :: t) :=
    (List.pairwise_cons.mp h_pw_abc).2
  have h_pw_c : List.Pairwise R (c :: t) :=
    (List.pairwise_cons.mp h_pw_bc).2
  have h_a_ge : ∀ y ∈ b :: c :: t, a ≥ y := by
    intro y hy
    exact (List.pairwise_cons.mp h_pw_abc).1 y hy
  have h_b_ge : ∀ y ∈ c :: t, b ≥ y := by
    intro y hy
    exact (List.pairwise_cons.mp h_pw_bc).1 y hy
  have h_c_ge : ∀ y ∈ t, c ≥ y := by
    intro y hy
    exact (List.pairwise_cons.mp h_pw_c).1 y hy
  have ha_6k : a ≥ 6 * k := by
    exact
      imo_2025_p4_2_3_1 x k (a :: b :: c :: t) (id (Eq.symm hL_eq)) hd1_mem a b c t rfl h_pw_abc
        h_a_ge
  have hb_4k : b ≥ 4 * k := by
    apply imo_2025_p4_2_3_2 x k hk R rfl L rfl hk1 hd1_mem hd2_mem hd3_mem a b c t hL_eq h_pw_abc
      h_pw_bc h_pw_c h_a_ge h_b_ge h_c_ge ha_6k
  have hc_3k : c ≥ 3 * k := by
    have h_mem : 3 * k ∈ a :: b :: c :: t := by
      exact imo_2025_p4_2_3_3 x k hd3_mem (a :: b :: c :: t) (id (Eq.symm hL_eq)) a b c t rfl
    simp only [List.mem_cons] at h_mem
    have ha : a ≥ 6 * k := ha_6k
    have hb : b ≥ 4 * k := hb_4k
    have hk_pos : k ≥ 1 := hk1
    rcases h_mem with rfl | rfl | rfl | hl3
    .
      omega
    .
      omega
    .
      omega
    .
      exact h_c_ge _ hl3
  have h_fx_abc : f x = a + b + c := by
    calc f x = (fun (w : ℕ) => (w.properDivisors.sort R)[(0 : ℕ)]! + (w.properDivisors.sort R)[(1 : ℕ)]! + (w.properDivisors.sort R)[(2 : ℕ)]!) x := by rw [h_f]
         _ = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := rfl
         _ = (a :: b :: c :: t)[(0:ℕ)]! + (a :: b :: c :: t)[(1:ℕ)]! + (a :: b :: c :: t)[(2:ℕ)]! := by rw [hL_eq]
         _ = a + b + c := rfl
  have h_f_ge_13 : f x ≥ 13 * k := by
    rw [h_fx_abc]
    omega
  have h_12f : 12 * f x ≥ 156 * k := by omega
  have h_13x : 13 * x = 156 * k := by
    calc 13 * x = 13 * (12 * k) := by rw [hk]
         _ = 156 * k := by ring
  omega

lemma imo_2025_p4_2_1 (x : ℕ) (k : ℕ) (hk : x = (12 : ℕ) * k) (q2 : ℕ) (hq2x : q2 ∣ x) (hd2 : (3 : ℕ) ≤ q2) :
  (3 : ℕ) * (x / q2) ≤ x := by
  have h3 : x = q2 * (x / q2) + (x % q2) := Eq.symm (Nat.div_add_mod x q2)
  have h4 : x % q2 = 0 := Nat.mod_eq_zero_of_dvd hq2x
  have h5 : x = q2 * (x / q2) + 0 := by
    calc
      x = q2 * (x / q2) + (x % q2) := h3
      _ = q2 * (x / q2) + 0 := by rw [h4]
  have h6 : q2 * (x / q2) + 0 = q2 * (x / q2) := Nat.add_zero (q2 * (x / q2))
  have h7 : x = q2 * (x / q2) := Eq.trans h5 h6
  have h8 : ∀ a b c : ℕ, a ≤ b → a * c ≤ b * c := by
    intro a b c hab
    exact Nat.mul_le_mul_right c hab
  have h9 : (3 : ℕ) ≤ q2 → (3 : ℕ) * (x / q2) ≤ q2 * (x / q2) := h8 (3 : ℕ) q2 (x / q2)
  have h10 : (3 : ℕ) * (x / q2) ≤ q2 * (x / q2) := h9 hd2
  have h11 : q2 * (x / q2) = x := Eq.symm h7
  have h12 : (3 : ℕ) * (x / q2) ≤ x := by
    calc
      (3 : ℕ) * (x / q2) ≤ q2 * (x / q2) := h10
      _ = x := h11
  exact h12

lemma imo_2025_p4_2_0 (x q1 : ℕ) (hq1_gt : (1 : ℕ) < q1) (hq1x : q1 ∣ x) (hd1 : (2 : ℕ) ≤ q1) :
  (2 : ℕ) * (x / q1) ≤ x := by
  have h_step2 : q1 * (x / q1) = x := by
    rw [Nat.mul_comm q1 (x / q1)]
    exact Nat.div_mul_cancel hq1x
  have h_step3 : 2 * (x / q1) ≤ q1 * (x / q1) := by
    exact Nat.mul_le_mul_right (x / q1) hd1
  have h_step4 : 2 * (x / q1) ≤ x := by
    calc 2 * (x / q1) ≤ q1 * (x / q1) := h_step3
      _ = x := h_step2
  exact h_step4

lemma imo_2025_p4_2
  (f : ℕ → ℕ)
  (h_f : f =
    fun (x : ℕ) =>
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
          (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!)
  (step1 :
    ∀ (x : ℕ),
      (3 : ℕ) ≤ x.properDivisors.card →
        ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
          (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3) :
  ∀ (x : ℕ), (12 : ℕ) ∣ x → (3 : ℕ) ≤ x.properDivisors.card → (12 : ℕ) * f x = (13 : ℕ) * x := by
  intro x h_div_12 h_card
  obtain ⟨k, hk⟩ := h_div_12
  obtain ⟨q1, q2, q3, hq1_gt, hq12, hq23, hq1x, hq2x, hq3x, hfx⟩ := step1 x h_card
  have hd1 : 2 ≤ q1 := hq1_gt
  have hd2 : 3 ≤ q2 := by omega
  have hd3 : 4 ≤ q3 := by omega
  have term1_bound : 12 * (x / q1) ≤ 6 * x := by
    have h1 : 2 * (x / q1) ≤ x := by
      exact imo_2025_p4_2_0 x q1 hq1_gt hq1x hq1_gt
    omega
  have term2_bound : 12 * (x / q2) ≤ 4 * x := by
    have h2 : 3 * (x / q2) ≤ x := by
      exact imo_2025_p4_2_1 x k hk q2 hq2x hd2
    omega
  have term3_bound : 12 * (x / q3) ≤ 3 * x := by
    have h3 : 4 * (x / q3) ≤ x := by
      exact imo_2025_p4_2_2 x q3 hq3x hd3
    omega
  have h_upper : 12 * f x ≤ 13 * x := by
    calc
      12 * f x = 12 * (x / q1 + x / q2 + x / q3) := by rw [hfx]
      _ = 12 * (x / q1) + 12 * (x / q2) + 12 * (x / q3) := by rw [mul_add, mul_add]
      _ ≤ 6 * x + 4 * x + 3 * x := by omega
      _ = 13 * x := by ring
  have h_lower : 13 * x ≤ 12 * f x := by exact imo_2025_p4_2_3 f h_f x h_card k hk
  calc
    12 * f x = 13 * x := by omega

lemma imo_2025_p4_0_9_0 (x : ℕ) :
  (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2).Nodup := by
  apply Finset.sort_nodup

lemma imo_2025_p4_0_9 (x : ℕ) (L : List ℕ) (h_L : L = x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  L.Nodup := by
  subst h_L
  exact imo_2025_p4_0_9_0 x

lemma imo_2025_p4_0_7 (L : List ℕ) (d0 d1 d2 : ℕ) (L3 : List ℕ)
  (hL_shape : L = d0 :: d1 :: d2 :: L3)
  (hl_sorted : List.Sorted (fun (x y : ℕ) => x ≥ y) L) :
  d2 ≤ d1 := by
  rw [hL_shape] at hl_sorted
  have h1 := (List.pairwise_cons.mp hl_sorted).2
  have h2 := (List.pairwise_cons.mp h1).1
  exact h2 d2 (List.Mem.head _)

lemma imo_2025_p4_0_3 (x d q : ℕ) (hx_pos : (0 : ℕ) < x) (h_q : q = x / d) (hd_dvd : d ∣ x) (hd_lt_x : d < x) (hd_pos : (0 : ℕ) < d) (hq_mul_d : q * d = x) (hd_mul_q : d * q = x) :
  (0 : ℕ) < q := by
  have step2 : q = 0 ∨ (0 : ℕ) < q := Nat.eq_zero_or_pos q
  have step10 : q ≠ 0 := by
    intro step3
    have step4 : (0 : ℕ) * d = x := by
      have h_temp : q * d = x := hq_mul_d
      rw [step3] at h_temp
      exact h_temp
    have step5 : (0 : ℕ) * d = 0 := zero_mul d
    have step6 : x = (0 : ℕ) * d := Eq.symm step4
    have step7 : x = 0 := Eq.trans step6 step5
    have step8 : (0 : ℕ) < 0 := by
      have h_temp : (0 : ℕ) < x := hx_pos
      rw [step7] at h_temp
      exact h_temp
    have step9 : ¬ ((0 : ℕ) < 0) := lt_irrefl (0 : ℕ)
    exact step9 step8
  exact Or.elim step2
    (fun step3_true => False.elim (step10 step3_true))
    (fun h_pos => h_pos)

lemma imo_2025_p4_0_0
  (x : ℕ)
  (a : (3 : ℕ) ≤ x.properDivisors.card)
  (hx_pos : (0 : ℕ) < x)
  (L : List ℕ)
  (h_L : L = x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  L.length = x.properDivisors.card := by
  have h_eq : L = x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2) := h_L
  have h_len_eq : L.length = (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)).length := by
    rw [h_eq]
  have h_sort_card : (x.properDivisors.sort (fun (x1 x2 : ℕ) => x1 ≥ x2)).length = x.properDivisors.card := by
    rw [Finset.length_sort]
  rw [h_len_eq, h_sort_card]

lemma imo_2025_p4_0_8 (x : ℕ) (L : List ℕ) (h_L : L = x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2) :
  L.Nodup := by
  subst h_L
  simp

lemma imo_2025_p4_0_6 (x : ℕ) (L : List ℕ) (h_L : L = x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)
  (d0 d1 d2 : ℕ) (L3 : List ℕ) (hL_shape : L = d0 :: d1 :: d2 :: L3)
  (hl_sorted : List.Sorted (fun (x y : ℕ) => x ≥ y) L) :
  d1 ≤ d0 := by
  have step2 : List.Sorted (fun (x y : ℕ) => x ≥ y) (d0 :: d1 :: d2 :: L3) := by
    have hl_sorted_copy := hl_sorted
    rw [hL_shape] at hl_sorted_copy
    exact hl_sorted_copy
  have step3 : List.Pairwise (fun (x y : ℕ) => x ≥ y) (d0 :: d1 :: d2 :: L3) :=
    step2
  have step4 : (∀ a' ∈ d1 :: d2 :: L3, (fun (x y : ℕ) => x ≥ y) d0 a') ∧ List.Pairwise (fun (x y : ℕ) => x ≥ y) (d1 :: d2 :: L3) :=
    List.pairwise_cons.mp step3
  have step5 : ∀ a' ∈ d1 :: d2 :: L3, (fun (x y : ℕ) => x ≥ y) d0 a' :=
    step4.left
  have step6 : d1 ∈ d1 :: d2 :: L3 := by
    apply List.mem_cons_self
  have step7 : (fun (x y : ℕ) => x ≥ y) d0 d1 :=
    step5 d1 step6
  have step8 : d0 ≥ d1 :=
    step7
  have step9 : d1 ≤ d0 :=
    step8
  exact step9

lemma imo_2025_p4_0_5 (x d q : ℕ) (hx_pos : (0 : ℕ) < x) (hq_def : q = x / d) (hd_dvd : d ∣ x) (hd_lt_x : d < x) (hd_pos : (0 : ℕ) < d) (hq_mul_d : q * d = x) (hd_mul_q : d * q = x) (hq_pos : (0 : ℕ) < q) (hq_dvd : q ∣ x) :
  x / q = d :=
by
  have step2 : x = d * q := Eq.symm hd_mul_q
  have step3 : x / q = (d * q) / q := congrArg (fun w => w / q) step2
  have step4 : ∀ m n : ℕ, 0 < n → (m * n) / n = m := by
    intro m n hn
    exact Nat.mul_div_cancel m hn
  have step5 : 0 < q → (d * q) / q = d := step4 d q
  have step6 : (d * q) / q = d := step5 hq_pos
  exact Eq.trans step3 step6

lemma imo_2025_p4_0_1 (x : ℕ) (k : ℕ) (hk : x = (0 : ℕ) * k) :
  x = (0 : ℕ) := by
  rw [hk]
  rw [zero_mul]

lemma imo_2025_p4_0_2 (x : ℕ) (hx_pos : (0 : ℕ) < x) (d : ℕ) (q : ℕ) (h_q : q = x / d) (hd_dvd : d ∣ x) (hd_lt_x : d < x) (hd_pos : (0 : ℕ) < d) (hq_mul_d : q * d = x) :
  d * q = x := by
  have h_comm : d * q = q * d := Nat.mul_comm d q
  rw [h_comm]
  exact hq_mul_d

lemma imo_2025_p4_0_4 (x d : ℕ) (hx_pos : (0 : ℕ) < x) (hd_S : d ∈ x.properDivisors)
    (hd_dvd : d ∣ x) (hd_lt_x : d < x) (hd_pos : (0 : ℕ) < d) (q : ℕ)
    (h_q : q = x / d) (hq_mul_d : q * d = x) (hd_mul_q : d * q = x)
    (hq_pos : (0 : ℕ) < q) :
  q ∣ x := by
  exact ⟨d, hq_mul_d.symm⟩

lemma imo_2025_p4_0 (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) =>
    (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(0 : ℕ)]! +
        (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(1 : ℕ)]! +
      (x.properDivisors.sort fun (x1 x2 : ℕ) => x1 ≥ x2)[(2 : ℕ)]!) :
  ∀ (x : ℕ),
    (3 : ℕ) ≤ x.properDivisors.card →
      ∃ (q1 : ℕ) (q2 : ℕ) (q3 : ℕ),
        (1 : ℕ) < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧ f x = x / q1 + x / q2 + x / q3 := by
  intro x a
  have hx_pos : 0 < x := by
    cases x with
    | zero =>
      have h_card_0 : (0 : ℕ).properDivisors.card = 0 := rfl
      rw [h_card_0] at a
      omega
    | succ x' => exact Nat.zero_lt_succ x'
  let L := x.properDivisors.sort (fun x1 x2 : ℕ => x1 ≥ x2)
  have Hlen : L.length = (x.properDivisors).card := by exact imo_2025_p4_0_0 x a hx_pos L rfl
  have Hlen3 : 3 ≤ L.length := by omega
  obtain ⟨d0, d1, d2, L3, hL_shape⟩ : ∃ d0 d1 d2 L3, L = d0 :: d1 :: d2 :: L3 := by
    match h_list : L with
    | d0 :: d1 :: d2 :: L3 => exact ⟨d0, d1, d2, L3, rfl⟩
  have hfx : f x = d0 + d1 + d2 := by
    have h_eval : f x = L[(0:ℕ)]! + L[(1:ℕ)]! + L[(2:ℕ)]! := congrFun h_f x
    rw [h_eval, hL_shape]
    rfl
  have h_prop : ∀ d ∈ L,
      let q := x / d;
      0 < d ∧ d < x ∧ 0 < q ∧ q * d = x ∧ d * q = x ∧ q ∣ x ∧ x / q = d := by
    intro d hd
    let q := x / d
    have hd_S : d ∈ x.properDivisors := by
      rw [← Finset.mem_sort (r := fun x1 x2 : ℕ => x1 ≥ x2)]
      exact hd
    have hd_dvd : d ∣ x := (Nat.mem_properDivisors.mp hd_S).1
    have hd_lt_x : d < x := (Nat.mem_properDivisors.mp hd_S).2
    have hd_pos : 0 < d := by
      by_contra hc
      have h1 : d = 0 := by omega
      subst h1
      obtain ⟨k, hk⟩ := hd_dvd
      have h2 : x = 0 := by exact imo_2025_p4_0_1 x k hk
      omega
    have hq_mul_d : q * d = x := Nat.div_mul_cancel hd_dvd
    have hd_mul_q : d * q = x := by
      exact imo_2025_p4_0_2 x hx_pos d q rfl hd_dvd hd_lt_x hd_pos hq_mul_d
    have hq_pos : 0 < q := by exact (Nat.lt_div_iff_mul_lt' hd_dvd (0 : ℕ)).mpr hx_pos
    have hq_dvd : q ∣ x := by exact div_dvd_of_dvd hd_dvd
    have h_div_q : x / q = d := by
      exact imo_2025_p4_0_5 x d q hx_pos rfl hd_dvd hd_lt_x hd_pos hq_mul_d hd_mul_q hq_pos hq_dvd
    exact ⟨hd_pos, hd_lt_x, hq_pos, hq_mul_d, hd_mul_q, hq_dvd, h_div_q⟩
  have hd0_mem : d0 ∈ L := by rw [hL_shape]; simp
  have hd1_mem : d1 ∈ L := by rw [hL_shape]; simp
  have hd2_mem : d2 ∈ L := by rw [hL_shape]; simp
  let q1 := x / d0
  let q2 := x / d1
  let q3 := x / d2
  have h_d0_prop := h_prop d0 hd0_mem
  have hd0_pos := h_d0_prop.1
  have hd0_lt := h_d0_prop.2.1
  have hq1_pos := h_d0_prop.2.2.1
  have hd0_mul_q1 := h_d0_prop.2.2.2.2.1
  have hq1_dvd := h_d0_prop.2.2.2.2.2.1
  have h_q1_div := h_d0_prop.2.2.2.2.2.2
  have h_d1_prop := h_prop d1 hd1_mem
  have hd1_pos := h_d1_prop.1
  have hd1_lt := h_d1_prop.2.1
  have hq2_pos := h_d1_prop.2.2.1
  have hd1_mul_q2 := h_d1_prop.2.2.2.2.1
  have hq2_dvd := h_d1_prop.2.2.2.2.2.1
  have h_q2_div := h_d1_prop.2.2.2.2.2.2
  have h_d2_prop := h_prop d2 hd2_mem
  have hd2_pos := h_d2_prop.1
  have hd2_lt := h_d2_prop.2.1
  have hq3_pos := h_d2_prop.2.2.1
  have hd2_mul_q3 := h_d2_prop.2.2.2.2.1
  have hq3_dvd := h_d2_prop.2.2.2.2.2.1
  have h_q3_div := h_d2_prop.2.2.2.2.2.2
  have hl_sorted : List.Sorted (fun x y => x ≥ y) L := Finset.sort_sorted _ _
  have h_d0_ge_d1 : d1 ≤ d0 := by
    exact
      imo_2025_p4_0_6 x (x.properDivisors.sort fun (x1 x2 : ℕ) ↦ x1 ≥ x2) rfl d0 d1 d2 L3 hL_shape
        hl_sorted
  have h_d1_ge_d2 : d2 ≤ d1 := by exact imo_2025_p4_0_7 L d0 d1 d2 L3 hL_shape hl_sorted
  have hd0_neq_d1 : d0 ≠ d1 := by
    have hl : L.Nodup := by exact imo_2025_p4_0_9_0 x
    rw [hL_shape, List.nodup_cons] at hl
    intro hc
    rw [hc] at hl
    exact hl.1 (by simp)
  have hd1_neq_d2 : d1 ≠ d2 := by
    have hl : L.Nodup := by exact imo_2025_p4_0_9_0 x
    rw [hL_shape, List.nodup_cons] at hl
    have hl2 := hl.2
    rw [List.nodup_cons] at hl2
    intro hc
    rw [hc] at hl2
    exact hl2.1 (by simp)
  have hd0_gt_d1 : d1 < d0 := lt_of_le_of_ne h_d0_ge_d1 hd0_neq_d1.symm
  have hd1_gt_d2 : d2 < d1 := lt_of_le_of_ne h_d1_ge_d2 hd1_neq_d2.symm
  have h_1_lt_q1 : 1 < q1 := by
    have h_lt : d0 * 1 < d0 * q1 := by
      calc d0 * 1 = d0 := Nat.mul_one d0
           _ < x := hd0_lt
           _ = d0 * q1 := hd0_mul_q1.symm
    exact Nat.lt_of_mul_lt_mul_left h_lt
  have h_q1_lt_q2 : q1 < q2 := by
    have h_lt : d1 * q1 < d1 * q2 := by
      calc d1 * q1 < d0 * q1 := Nat.mul_lt_mul_of_pos_right hd0_gt_d1 hq1_pos
           _ = x := hd0_mul_q1
           _ = d1 * q2 := hd1_mul_q2.symm
    exact Nat.lt_of_mul_lt_mul_left h_lt
  have h_q2_lt_q3 : q2 < q3 := by
    have h_lt : d2 * q2 < d2 * q3 := by
      calc d2 * q2 < d1 * q2 := Nat.mul_lt_mul_of_pos_right hd1_gt_d2 hq2_pos
           _ = x := hd1_mul_q2
           _ = d2 * q3 := hd2_mul_q3.symm
    exact Nat.lt_of_mul_lt_mul_left h_lt
  have hfx_div : f x = x / q1 + x / q2 + x / q3 := by
    rw [hfx, ← h_q1_div, ← h_q2_div, ← h_q3_div]
  exact ⟨q1, q2, q3, h_1_lt_q1, h_q1_lt_q2, h_q2_lt_q3, hq1_dvd, hq2_dvd, hq3_dvd, hfx_div⟩

theorem imo_2025_p4 :
    { a₁ | ∃ a : ℕ → ℕ,
      (∀ n, 0 < a n) ∧
      (∀ n, 3 ≤ (a n).properDivisors.card) ∧
      (∀ n, a (n+1) =
        ((a n).properDivisors.sort (· ≥ ·))[0]! +
        ((a n).properDivisors.sort (· ≥ ·))[1]! +
        ((a n).properDivisors.sort (· ≥ ·))[2]!) ∧
      a₁ = a 0
    } = { n | ∃ a m, m.Coprime 10 ∧ n = 6 * 12 ^ a * m } := by
  let f : ℕ → ℕ := fun x ↦
    ((x.properDivisors.sort (· ≥ ·))[0]!) +
    ((x.properDivisors.sort (· ≥ ·))[1]!) +
    ((x.properDivisors.sort (· ≥ ·))[2]!)
  have step1 : ∀ x, 3 ≤ x.properDivisors.card →
    ∃ q1 q2 q3, 1 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧
    q1 ∣ x ∧ q2 ∣ x ∧ q3 ∣ x ∧
    f x = x / q1 + x / q2 + x / q3 := by
    exact fun (x : ℕ) (a : (3 : ℕ) ≤ x.properDivisors.card) ↦ imo_2025_p4_0 f rfl x a
  have step2 : ∀ x, Odd x → 3 ≤ x.properDivisors.card →
    Odd (f x) ∧ 105 * f x ≤ 71 * x := by
    exact fun (x : ℕ) (a : Odd x) (a_1 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_1 f rfl step1 x a a_1
  have step3_1 : ∀ x, 12 ∣ x → 3 ≤ x.properDivisors.card →
    12 * f x = 13 * x := by
    exact fun (x : ℕ) (a : (12 : ℕ) ∣ x) (a_1 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_2 f rfl step1 x a a_1
  have step3_2_1 : ∀ x m, x = 6 * m → Odd m → m.Coprime 10 → 3 ≤ x.properDivisors.card →
    f x = x := by
    exact
      fun (x m : ℕ) (a : x = (6 : ℕ) * m) (a_1 : Odd m) (a_2 : m.Coprime (10 : ℕ))
        (a_3 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_3 f rfl step1 step2 step3_1 x m a a_1 a_2 a_3
  have step3_2_2 : ∀ x k, x = 30 * k → Odd k → 3 ≤ x.properDivisors.card →
    Odd (f x) ∧ f x = 31 * k := by
    exact
      fun (x k : ℕ) (a : x = (30 : ℕ) * k) (a_1 : Odd k) (a_2 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_4 f rfl step1 x k a a_1 a_2
  have step4 : ∀ x, Even x → ¬(4 ∣ x) → ¬(3 ∣ x) → 3 ≤ x.properDivisors.card →
    Odd (f x) ∨ (f x < x ∧ ¬(3 ∣ f x)) := by
    exact
      fun (x : ℕ) (a : Even x) (a_1 : ¬(4 : ℕ) ∣ x) (a_2 : ¬(3 : ℕ) ∣ x)
        (a_3 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_5 f rfl step1 x a a_1 a_2 a_3
  have step5 : ∀ x, 4 ∣ x → ¬(3 ∣ x) → 3 ≤ x.properDivisors.card →
    f x < x ∧ ¬(3 ∣ f x) := by
    exact
      fun (x : ℕ) (a : (4 : ℕ) ∣ x) (a_1 : ¬(3 : ℕ) ∣ x) (a_2 : (3 : ℕ) ≤ x.properDivisors.card) ↦
      imo_2025_p4_6 f rfl step1 x a a_1 a_2
  have step6 : { n | ∃ a m, m.Coprime 10 ∧ n = 6 * 12 ^ a * m } ⊆
    { a₁ | ∃ a : ℕ → ℕ,
      (∀ n, 0 < a n) ∧
      (∀ n, 3 ≤ (a n).properDivisors.card) ∧
      (∀ n, a (n+1) =
        ((a n).properDivisors.sort (· ≥ ·))[0]! +
        ((a n).properDivisors.sort (· ≥ ·))[1]! +
        ((a n).properDivisors.sort (· ≥ ·))[2]!) ∧
      a₁ = a 0 } := by
    exact imo_2025_p4_7
  have step7 : { a₁ | ∃ a : ℕ → ℕ,
      (∀ n, 0 < a n) ∧
      (∀ n, 3 ≤ (a n).properDivisors.card) ∧
      (∀ n, a (n+1) =
        ((a n).properDivisors.sort (· ≥ ·))[0]! +
        ((a n).properDivisors.sort (· ≥ ·))[1]! +
        ((a n).properDivisors.sort (· ≥ ·))[2]!) ∧
      a₁ = a 0 } ⊆
    { n | ∃ a m, m.Coprime 10 ∧ n = 6 * 12 ^ a * m } := by
    apply imo_2025_p4_8 f rfl step1 step2 step3_1 step3_2_1 step3_2_2 step4 step5 step6
  exact Set.Subset.antisymm step7 step6

#print axioms imo_2025_p4
