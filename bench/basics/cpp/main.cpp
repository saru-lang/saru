// The tasks of BVR-41, the suite of the language Blood, with the standard library of C++:
// basics TASK TIMES.
#include <chrono>
#include <cstdio>
#include <functional>
#include <map>

#include "calls.hpp"
#include "computations.hpp"
#include "diff.hpp"
#include "formats.hpp"
#include "lists.hpp"
#include "maps.hpp"
#include "texts.hpp"
#include "trees.hpp"

using Task = std::function<u64()>;

// A task with its input, which is made first and not measured.
template <typename Input, typename F>
Task with(Input input, F run) {
    return [input = std::move(input), run] { return run(input); };
}

const std::map<std::string, std::function<Task()>> tasks{
    {"vec_sum_i64", [] { return with(make_words(4000000), total); }},
    {"bytes_eq", [] { return [a = make_bytes(8388608), b = make_bytes(8388608)] { return equal(a, b); }; }},
    {"arena_alloc_20k", [] { return with(20000, arena); }},
    {"bitset_and", [] { return [a = make_bits(10000000, 0), b = make_bits(10000000, 999)] { return both(a, b); }; }},
    {"vec_sort_str", [] { return with(200, sort_texts); }},
    {"vec_sort_u64", [] { return with(64, sort_numbers); }},
    {"bytes_push", [] { return with(4000000, push_bytes); }},
    {"vec_index_write", [] { return with(4000000, replace); }},
    {"vec_push_pop", [] { return with(4000000, push_pop); }},
    {"vec_push", [] { return with(4000000, push); }},
    {"closure_hof_chain", [] { return [xs = make_chained(500000)] { return chain(xs, 16384); }; }},
    {"str_split_lines", [] { return with(make_text(4194304), lines); }},
    {"u64_to_str", [] { return with(make_words(4000000), written); }},
    {"str_to_u64", [] { return with(make_decimals(200000), read); }},
    {"str_push", [] { return with(1000000, push_text); }},
    {"str_join", [] { return with(200000, join_all); }},
    {"bytes_find_any", [] { return with(make_source(8388608), find); }},
    {"utf8_validate_16mb", [] { return [s = make_utf8(16777216), bad = make_invalid()] { return valid(s, bad); }; }},
    {"f64_parse_and_fmt", [] { return with(make_floats(100000), floats); }},
    {"interner_100k", [] { return with(make_numbered("k", 100000), intern); }},
    {"map_u64_lookup", [] { return [m = make_map(200000)] { return look_up(m, 200000); }; }},
    {"map_str_insert", [] { return with(make_numbered("k", 100000), insert); }},
    {"map_count_words", [] { return with(2000000, count_words); }},
    {"map_insert_u64", [] { return with(1024, fill); }},
    {"hashmap", [] { return with(262144, mixed); }},
    {"nested_map_vec_mut", [] { return [names = make_symbols(2000)] { return group(names, 200000); }; }},
    {"hex_encode", [] { return with(make_bytes(2097152), encode); }},
    {"hex_decode", [] { return with(to_hex(make_bytes(2097152)), decode); }},
    {"json_parse", [] { return with(make_json(20000), parse_json); }},
    {"wire_varint_codec", [] { return with(make_batch(250000), wire); }},
    {"sha256_16mb", [] { return with(make_bytes(16777216), hash); }},
    {"heapsort", [] { return with(1048576, heap); }},
    {"nbody", [] { return with(2000000, planets); }},
    {"particles", [] { return [] { return move_particles(4096, 20000); }; }},
    {"ast_enum_fold", [] { return [f = make_forest(1000, 100)] { return evaluate_all(f, 4); }; }},
    {"diff_10k", [] { return [a = make_lines(10000, false), b = make_lines(10000, true)] { return compare(a, b); }; }},
    {"fails_propagate", [] { return with(200000, failing); }},
    {"service_dispatch", [] { return with(2000000, score); }},
    {"alloc_churn_mixed", [] { return with(200000, churn); }},
};

int main(int argc, char** argv) {
    if (argc != 3 || !tasks.contains(argv[1])) return 1;
    Task task = tasks.at(argv[1])();
    for (int i = std::stoi(argv[2]); i > 0; i--) {
        auto from = std::chrono::steady_clock::now();
        u64 sum = task();
        std::chrono::nanoseconds took = std::chrono::steady_clock::now() - from;
        std::printf("%016llx %lld\n", (unsigned long long)sum, (long long)took.count());
    }
}
