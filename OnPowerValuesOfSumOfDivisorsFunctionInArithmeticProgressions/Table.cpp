// Independent numerical check of Table 1. This file is outside the Lean proofs.
// Sieve blocks of integers and multiply the geometric sums for each prime power.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>

int main() {
    constexpr int limit = 100000000, block = 100000;
    std::vector<int> primes;
    for (int n = 2; n <= 10000; ++n) {
        bool prime = true;
        for (int p : primes) {
            if (p * p > n) break;
            if (n % p == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(n);
    }
    std::vector<int> rest(block);
    std::vector<std::uint64_t> sigma(block);
    int count[2] = {}, next = 100;
    std::puts("x,N0,N1,ratio");
    for (int start = 1; start <= limit; start += block) {
        for (int i = 0; i < block; ++i) {
            rest[i] = start + i;
            sigma[i] = 1;
        }
        for (int p : primes) {
            if (p * p > start + block - 1) break;
            for (int i = (p - start % p) % p; i < block; i += p) {
                std::uint64_t sum = 1;
                do {
                    rest[i] /= p;
                    sum = sum * p + 1;
                } while (rest[i] % p == 0);
                sigma[i] *= sum;
            }
        }
        for (int i = 0; i < block; ++i) {
            int n = start + i;
            if (n % 7 < 2) {
                if (rest[i] > 1) sigma[i] *= 1 + rest[i];
                auto r = static_cast<std::uint64_t>(std::sqrt(double(sigma[i])));
                while (r * r > sigma[i]) --r;
                while ((r+1) * (r+1) <= sigma[i]) ++r;
                if (r * r == sigma[i]) ++count[n % 7];
            }
            if (n == next) {
                std::printf("%d,%d,%d,%.10f\n", n, count[0], count[1],
                            double(count[0]) / count[1]);
                next *= 10;
            }
        }
    }
}
