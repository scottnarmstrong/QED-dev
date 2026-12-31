CXX ?= g++
CXXFLAGS ?= -O3 -march=native -std=c++17 -Wall -Wextra -Wno-sign-compare -fopenmp
ZSTD_LIBS ?= -lzstd
GMP_LIBS ?= -lgmpxx -lgmp
PROGRAMS = lift recover verify compare certify

.PHONY: all example
all: $(PROGRAMS)

lift: lift.cpp common.h factors.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(LDFLAGS) -o $@ $< $(ZSTD_LIBS)
recover verify: %: %.cpp common.h factors.h exact.h verify.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(LDFLAGS) -o $@ $< $(ZSTD_LIBS) $(GMP_LIBS)
compare: compare.cpp common.h exact.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(LDFLAGS) -o $@ $< $(ZSTD_LIBS) $(GMP_LIBS)
certify: certify.cpp common.h factors.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(LDFLAGS) -o $@ $< $(ZSTD_LIBS) $(GMP_LIBS)

example: all
	OMP_NUM_THREADS=1 ./certify example/settings.txt
	OMP_NUM_THREADS=1 ./lift example/settings.txt 3 1
	OMP_NUM_THREADS=1 ./recover example/settings.txt 3 30 example-run/recovered.txt
	OMP_NUM_THREADS=1 ./compare 2 30 4 example-run/recovered.txt example/expected.txt
	# Change the identically zero third row to the constant 1.
	awk 'NR == 3 { $$0 = "R 0 1 0 1" } 1' example-run/recovered.txt > example-run/changed.txt
	@status=0; ./verify example/settings.txt 30 example-run/changed.txt || status=$$?; test "$$status" -eq 1
